/* runner.c: runs single x86-64 instructions on the processor of this machine and reports the full end state.

   runner --forms FORMS.tsv [--allow FORM]... [--part I/N] [--repeat R] CASES.bin     one JSON object on a line, stdout
   runner --cpu                                                                     one JSON object about the processor
   runner --forms FORMS.tsv --decode < one hex string per line                       form and length only, runs nothing

   How one case runs. README.md says why.
     1. fork. The child asks to be traced, maps one small stub page (`syscall; int3`) and stops.
     2. The parent makes the child unmap everything but the stub, then map exactly the pages of the case.
     3. The parent writes the page contents, then makes the child unmap the stub too.
     4. The parent reads /proc/PID/maps. Unless it lists exactly the wanted pages, the case is "not-run".
     5. The parent sets all registers, reads them back, and does one PTRACE_SINGLESTEP.
     6. It reads the registers, the signal and every mapped byte, and kills the child.
   So nothing of the runner is in the child's memory or registers when the instruction runs.
   A failure of the runner itself (fork, ptrace) ends the program with status 3. It is never a result. */
#define _GNU_SOURCE
#include <cpuid.h>
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdarg.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/ptrace.h>
#include <sys/syscall.h>
#include <sys/user.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

typedef uint8_t u8; typedef uint16_t u16; typedef uint32_t u32; typedef unsigned long long u64;  /* the type of the fields of user_regs_struct */

#ifndef MAP_FIXED_NOREPLACE
#define MAP_FIXED_NOREPLACE 0x100000
#endif
#define PAGE 4096ull
#define USER_TOP 0x7ffffffff000ull      /* first address that user space cannot map, with 4-level paging */
#define VSYSCALL 0xffffffffff600000ull
#define MAXPAGES 64
#define STATUS_FLAGS 0x8d5ull           /* CF PF AF ZF SF OF */
#define DF 0x400ull
#define HIDDEN_FLAGS 0x10100ull         /* TF and RF belong to single-stepping */

static const char *REG[16] = {"rax","rcx","rdx","rbx","rsp","rbp","rsi","rdi","r8","r9","r10","r11","r12","r13","r14","r15"};

static void die(const char *what) { fprintf(stderr, "runner failed: %s: %s\n", what, strerror(errno)); exit(3); }

/* ---------- cases, as cases.py writes them (little endian, no padding) ---------- */

struct __attribute__((packed)) CaseHead {
  u8 id[16]; u64 number; u8 refuse, nbytes, bytes[16]; u64 regs[16]; u64 rip; u8 flags, df; u16 npages; };
struct __attribute__((packed)) PageHead { u64 base; u8 perm, fill; u16 nover; };
struct __attribute__((packed)) Over { u16 off; u8 val; };

struct Pg { u64 base; int prot; int extra; u8 data[PAGE]; };
static struct Pg pg[MAXPAGES + 2];
static int npg;

/* ---------- the decoder: which form, how long, which memory ---------- */

struct Access { u64 at; int size; };
struct Ins { char form[64]; int len; struct Access acc[2]; int nacc; };

static const char *CC[16] = {"o","no","b","ae","e","ne","be","a","s","ns","p","np","l","ge","le","g"};
static const char *BIN[8] = {"add","or","adc","sbb","and","sub","xor","cmp"};

struct Dec { const u8 *b; int n, i, bad; int opsize, w, r, x, bb; const u64 *regs; u64 rip;
             int mem, regf; int rel; u64 ea; };

static int byte(struct Dec *d) { if (d->i >= d->n) { d->bad = 1; return 0; } return d->b[d->i++]; }
static int64_t imm(struct Dec *d, int size) {
  u64 v = 0; for (int k = 0; k < size; k++) v |= (u64)byte(d) << (8 * k);
  int s = 64 - 8 * size; return s ? (int64_t)(v << s) >> s : (int64_t)v; }
static void modrm(struct Dec *d) {
  int m = byte(d), mod = m >> 6, rm = m & 7; d->regf = (m >> 3 & 7) + d->r;
  if (mod == 3) { d->mem = 0; return; }
  d->mem = 1; u64 a = 0; int disp = mod == 0 ? 0 : mod == 1 ? 1 : 4;
  if (rm == 4) {
    int s = byte(d), index = (s >> 3 & 7) + d->x, base = s & 7;
    if (index != 4) a += d->regs[index] << (s >> 6);
    if (base == 5 && mod == 0) disp = 4; else a += d->regs[base + d->bb];
  } else if (rm == 5 && mod == 0) { d->rel = 1; disp = 4; }
  else a += d->regs[rm + d->bb];
  d->ea = a + (disp ? (u64)imm(d, disp) : 0); }

/* Returns 0 if the bytes are not in the table. The table is that of harness/DoppioDecode.lean. */
static int decode(const u8 *b, int n, const u64 *regs, u64 rip, struct Ins *o) {
  struct Dec D = {.b = b, .n = n, .regs = regs, .rip = rip}, *d = &D;
  memset(o, 0, sizeof *o);
  if (n > 0 && b[0] == 0x66) { d->opsize = 1; d->i = 1; }
  if (d->i < n && (b[d->i] & 0xf0) == 0x40) {
    int r = b[d->i++]; d->w = r >> 3 & 1; d->r = (r >> 2 & 1) * 8; d->x = (r >> 1 & 1) * 8; d->bb = (r & 1) * 8; }
  int v = d->w ? 64 : d->opsize ? 16 : 32, immv = d->opsize && !d->w ? 2 : 4;   /* REX.W wins over 66 */
  int size = v, op = byte(d), plain = 0, stack = 0, noaccess = 0;               /* size: width of the memory operand */
  char mn[24] = "", ops[40] = "", E[8];
  const char *S = v == 64 ? "q" : v == 32 ? "l" : "w";
#define NAMEE(sz) (size = (sz), snprintf(E, sizeof E, "%c%d", d->mem ? 'm' : 'r', (sz)))
#define OPS(...) snprintf(ops, sizeof ops, __VA_ARGS__)
#define MN(...) snprintf(mn, sizeof mn, __VA_ARGS__)
  if (op < 0x40 && (op & 7) < 6) {
    const char *k = BIN[op >> 3]; int z = op & 1 ? v : 8; MN("%s%s", k, z == 8 ? "b" : S);
    if ((op & 7) < 4) { modrm(d); NAMEE(z); if (op & 2) OPS("%s,r%d", E, z); else OPS("r%d,%s", z, E); }
    else { imm(d, z == 8 ? 1 : immv); OPS("imm,r%d", z); }
    plain = z == 16;
  } else if (op >= 0x50 && op < 0x58) { MN("pushq"); OPS("r64"); stack = -1; }
  else if (op >= 0x58 && op < 0x60) { MN("popq"); OPS("r64"); stack = 1; }
  else if (op >= 0x70 && op < 0x80) { MN("j%s", CC[op & 15]); OPS("label"); imm(d, 1); }
  else if (op >= 0xb8 && op < 0xc0) {
    imm(d, v / 8); if (v == 64) { MN("movabsq"); OPS("imm64,r64"); } else { MN("mov%s", S); OPS("imm,r%d", v); } plain = v == 16; }
  else switch (op) {
    case 0x63:
      if (!d->w) return 0;
      modrm(d); NAMEE(32); MN("movslq"); OPS("%s,r64", E); break;
    case 0x69: case 0x6b: modrm(d); NAMEE(v); imm(d, op == 0x69 ? immv : 1); MN("imul%s", S); OPS("imm,%s,r%d", E, v); plain = v == 16; break;
    case 0x6a: imm(d, 1); MN("pushq"); OPS("imm"); stack = -1; break;
    case 0x80: modrm(d); NAMEE(8); imm(d, 1); MN("%sb", BIN[d->regf & 7]); OPS("imm,%s", E); break;
    case 0x81: case 0x83: modrm(d); NAMEE(v); imm(d, op == 0x81 ? immv : 1); MN("%s%s", BIN[d->regf & 7], S); OPS("imm,%s", E); plain = v == 16; break;
    case 0x84: modrm(d); NAMEE(8); MN("testb"); OPS("r8,%s", E); break;
    case 0x85: modrm(d); NAMEE(v); MN("test%s", S); OPS("r%d,%s", v, E); plain = v == 16; break;
    case 0x87: modrm(d); NAMEE(v); MN("xchg%s", S); OPS("r%d,%s", v, E); plain = v == 16; break;
    case 0x88: modrm(d); NAMEE(8); MN("movb"); OPS("r8,%s", E); break;
    case 0x89: modrm(d); NAMEE(v); MN("mov%s", S); OPS("r%d,%s", v, E); plain = v == 16; break;
    case 0x8a: modrm(d); NAMEE(8); MN("movb"); OPS("%s,r8", E); break;
    case 0x8b: modrm(d); NAMEE(v); MN("mov%s", S); OPS("%s,r%d", E, v); plain = v == 16; break;
    case 0x8d: modrm(d); if (!d->mem) return 0; NAMEE(v); MN("lea%s", S); OPS("%s,r%d", E, v); plain = v == 16; noaccess = 1; break;
    case 0xa8: imm(d, 1); MN("testb"); OPS("imm,r8"); break;
    case 0xa9: imm(d, immv); MN("test%s", S); OPS("imm,r%d", v); plain = v == 16; break;
    case 0xc1: case 0xd1: case 0xd3: { modrm(d); NAMEE(v); if (op == 0xc1) imm(d, 1);
      int k = d->regf & 7; const char *s = k == 4 ? "shl" : k == 5 ? "shr" : k == 7 ? "sar" : NULL; if (!s) return 0;
      MN("%s%s", s, S); OPS("%s%s", op == 0xc1 ? "imm," : op == 0xd3 ? "cl," : "", E); plain = v == 16; break; }
    case 0xc3: MN("retq"); OPS("-"); stack = 1; break;
    case 0xc6: modrm(d); if (d->regf & 7) return 0; NAMEE(8); imm(d, 1); MN("movb"); OPS("imm,%s", E); break;
    case 0xc7: modrm(d); if (d->regf & 7) return 0; NAMEE(v); imm(d, immv); MN("mov%s", S); OPS("imm,%s", E); plain = v == 16; break;
    case 0xe8: imm(d, 4); MN("callq"); OPS("label"); stack = -1; break;
    case 0xe9: imm(d, 4); MN("jmp"); OPS("label"); break;
    case 0xeb: imm(d, 1); MN("jmp"); OPS("label"); break;
    case 0xf6: modrm(d); if (d->regf & 7) return 0; NAMEE(8); imm(d, 1); MN("testb"); OPS("imm,%s", E); break;
    case 0xf7: { modrm(d); NAMEE(v); plain = v == 16; static const char *N[8] = {"test", 0, "not", "neg", "mul", 0, "div", 0};
      int k = d->regf & 7; if (!N[k]) return 0; MN("%s%s", N[k], S); if (k == 0) { imm(d, immv); OPS("imm,%s", E); } else OPS("%s", E); break; }
    case 0xff: { modrm(d); int k = d->regf & 7;
      if (k < 2) { NAMEE(v); MN("%s%s", k ? "dec" : "inc", S); OPS("%s", E); plain = v == 16; }
      else if (k == 6) { NAMEE(64); MN("pushq"); OPS("%s", E); stack = -1; }
      else return 0;
      break; }
    case 0x0f: op = byte(d);
      if ((op & 0xf0) == 0x40) { modrm(d); NAMEE(v); MN("cmov%s%s", CC[op & 15], S); OPS("%s,r%d", E, v); plain = v == 16; }
      else if ((op & 0xf0) == 0x80) { imm(d, 4); MN("j%s", CC[op & 15]); OPS("label"); }
      else if ((op & 0xf0) == 0x90) { modrm(d); NAMEE(8); MN("set%s", CC[op & 15]); OPS("%s", E); }
      else if (op >= 0xc8 && op < 0xd0) { MN("bswap%s", S); OPS("r%d", v); plain = v == 16; }
      else if (op == 0x18) { modrm(d); if (!d->mem || (d->regf & 7) != 1) return 0; NAMEE(8); MN("prefetcht0"); OPS("m8"); noaccess = 1; }
      else if (op == 0xaf) { modrm(d); NAMEE(v); MN("imul%s", S); OPS("%s,r%d", E, v); plain = v == 16; }
      else if (op == 0xb6 || op == 0xb7) { int z = op == 0xb6 ? 8 : 16; modrm(d); NAMEE(z); MN("movz%c%s", z == 8 ? 'b' : 'w', S); OPS("%s,r%d", E, v); plain = v == 16; }
      else if (op == 0xbd) { modrm(d); NAMEE(v); MN("bsr%s", S); OPS("%s,r%d", E, v); plain = v == 16; }
      else return 0;                                    /* syscall is here */
      break;
    default: return 0;
  }
  if (d->bad || (d->opsize && !plain)) return 0;
  if (d->mem && !noaccess) o->acc[o->nacc++] = (struct Access){d->ea + (d->rel ? rip + d->i : 0), size / 8};
  if (stack) o->acc[o->nacc++] = (struct Access){stack < 0 ? regs[4] - 8 : regs[4], 8};
  o->len = d->i; snprintf(o->form, sizeof o->form, "%s %s", mn, ops);
  return 1; }

/* ---------- the list of forms ---------- */

static char forms[512][64]; static int nforms;
static void addform(const char *f) { if (nforms == 512 || strlen(f) > 63) { errno = 0; die("too many forms, or one too long"); } strcpy(forms[nforms++], f); }
static void readforms(const char *path) {
  FILE *f = fopen(path, "r"); char l[256]; if (!f) die(path);
  while (fgets(l, sizeof l, f)) {
    char *m = strtok(l, "\t\r\n"), *o = strtok(NULL, "\t\r\n"), t[128];
    if (!m || !o || !strcmp(m, "mnemonic") || !strcmp(m, "syscall")) continue;
    snprintf(t, sizeof t, "%s %s", m, o); addform(t); }
  fclose(f); if (!nforms) { errno = 0; die("no forms"); } }
static int listed(const char *f) { for (int i = 0; i < nforms; i++) if (!strcmp(forms[i], f)) return 1; return 0; }

/* ---------- one case ---------- */

static struct Pg *pageof(u64 a) { for (int i = 0; i < npg; i++) if (pg[i].base == (a & -PAGE)) return &pg[i]; return NULL; }
static char why[200];
static int refuse(const char *f, ...) { va_list v; va_start(v, f); vsnprintf(why, sizeof why, f, v); va_end(v); return 0; }

struct Obs { int fault; const char *kind; int sig, code; u64 addr; struct user_regs_struct r; int frame; };
static char out[2][1 << 20];

static u64 stub;                          /* where the stub page of this case goes */

static u64 *slot(struct user_regs_struct *r, int i) {
  u64 *p[16] = {&r->rax,&r->rcx,&r->rdx,&r->rbx,&r->rsp,&r->rbp,&r->rsi,&r->rdi,
    &r->r8,&r->r9,&r->r10,&r->r11,&r->r12,&r->r13,&r->r14,&r->r15};
  return p[i]; }

/* Checks what can be checked before running, and lays the code into the pages. */
static int prepare(const struct CaseHead *h, const struct Ins *in) {
  u64 first = h->rip & -PAGE, last = (h->rip + h->nbytes - 1) & -PAGE;
  if (h->rip + h->nbytes > USER_TOP || h->rip + h->nbytes < h->rip) return refuse("rip outside user space");
  for (int i = 0; i < npg; i++) {
    if (pg[i].base >= USER_TOP) return refuse("page %#llx outside user space", (unsigned long long)pg[i].base);
    if (!(pg[i].prot & PROT_READ) && pg[i].prot) return refuse("rights that the processor does not have (w or x without r)"); }
  for (int a = 0; a < in->nacc; a++) for (int k = 0; k < in->acc[a].size; k++) {
    u64 at = in->acc[a].at + k; struct Pg *p = pageof(at);
    if ((at & -PAGE) == VSYSCALL) return refuse("operand in the vsyscall page");
    int code = (at & -PAGE) == first || (at & -PAGE) == last;
    if (code && (!p || !(p->prot & PROT_READ))) return refuse("operand in the code page, which the case does not let it read");
    if (p && at - h->rip < h->nbytes && p->data[at - p->base] != h->bytes[at - h->rip])
      return refuse("operand in the code bytes, where the case's memory holds other bytes"); }
  for (u64 b = first;; b = last) {
    struct Pg *p = pageof(b);
    if (!p) { p = &pg[npg++]; memset(p, 0, sizeof *p); p->base = b; p->extra = 1; }
    p->prot |= PROT_READ | PROT_EXEC;
    if (b == last) break; }
  for (int k = 0; k < h->nbytes; k++) { struct Pg *p = pageof(h->rip + k); p->data[h->rip + k - p->base] = h->bytes[k]; }
  static const u64 at[] = {0x7e0000000000ull, 0x5a5a00000000ull, 0x333300000000ull, 0x111100000000ull}; /* the stub, away from the case */
  static u64 tries; stub = 0;
  for (int t = 0; t < 64 && !stub; t++) { u64 s = at[t & 3] + (tries++ % 1024) * 16 * PAGE; if (!pageof(s)) stub = s; }
  return stub ? 1 : refuse("no room for the stub"); }

/* Names the kind of the stop. TRAP_TRACE is the end of the single step; nothing else counts as a normal end. */
static int kindof(struct Obs *o) {
  o->fault = 1;
  switch (o->sig) {
    case SIGTRAP: if (o->code != TRAP_TRACE) return refuse("stopped by a trap that is not the single step (code %d)", o->code); o->fault = 0; o->kind = ""; break;
    case SIGFPE: o->kind = o->code == FPE_INTDIV ? "divide" : "other:sigfpe"; break;
    case SIGSEGV: o->kind = "memory"; break;                                              /* page fault, #GP */
    case SIGBUS: o->kind = o->code == BUS_ADRALN ? "other:alignment" : "memory"; break;   /* #AC, #SS */
    case SIGILL: o->kind = "other:invalidOpcode"; break;
    default: return refuse("stopped by signal %d", o->sig); }
  return 1; }

/* smoke/engine_signal.h is another way to run a case. It is for tests, never for results. */
#ifdef OTHER_ENGINE
#include OTHER_ENGINE
#else
#define ENGINE "ptrace"
/* ---------- control of the child ---------- */

static pid_t child; static int memfd = -1;
static struct user_regs_struct clean;

static int await(void) { int st; while (waitpid(child, &st, __WALL) < 0) if (errno != EINTR) die("waitpid");
  if (!WIFSTOPPED(st)) { fprintf(stderr, "child ended, status %#x\n", st); errno = 0; die("child ended"); } return WSTOPSIG(st); }
static void getregs(struct user_regs_struct *r) { if (ptrace(PTRACE_GETREGS, child, 0, r) < 0) die("PTRACE_GETREGS"); }
static void setregs(struct user_regs_struct *r) { if (ptrace(PTRACE_SETREGS, child, 0, r) < 0) die("PTRACE_SETREGS"); }

/* One system call in the child, through the stub. `last` unmaps the stub itself, so the return faults. */
static long inject(int last, long nr, u64 a, u64 b, u64 c, u64 d, u64 e, u64 f) {
  struct user_regs_struct r = clean;
  r.rip = stub; r.rax = nr; r.orig_rax = -1; r.rdi = a; r.rsi = b; r.rdx = c; r.r10 = d; r.r8 = e; r.r9 = f; r.eflags = 0x202;
  setregs(&r); if (ptrace(PTRACE_CONT, child, 0, 0) < 0) die("PTRACE_CONT");
  int s = await(); getregs(&r);
  if (last ? s != SIGSEGV || r.rip != stub + 2 : s != SIGTRAP || r.rip != stub + 3) {
    fprintf(stderr, "signal %d at %#llx\n", s, (unsigned long long)r.rip); errno = 0; die("stub"); }
  return (long)r.rax; }

static void begin(void) {
  child = fork(); if (child < 0) die("fork");
  if (child == 0) {
    u8 *p = mmap((void *)stub, PAGE, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
    if (p != (u8 *)stub) _exit(90);
    p[0] = 0x0f; p[1] = 0x05; p[2] = 0xcc;
    if (mprotect(p, PAGE, PROT_READ | PROT_EXEC) || ptrace(PTRACE_TRACEME, 0, 0, 0)) _exit(91);
    __asm__ volatile("int3"); _exit(92); }
  if (await() != SIGTRAP) { errno = 0; die("first stop"); }
  if (ptrace(PTRACE_SETOPTIONS, child, 0, PTRACE_O_EXITKILL) < 0) die("PTRACE_SETOPTIONS");
  getregs(&clean);
  char p[64]; snprintf(p, sizeof p, "/proc/%d/mem", child); memfd = open(p, O_RDWR | O_CLOEXEC); if (memfd < 0) die(p); }
static void end(void) { int st; close(memfd); kill(child, SIGKILL); while (waitpid(child, &st, __WALL) >= 0 && !WIFSIGNALED(st) && !WIFEXITED(st)); }

/* Does the child have exactly the pages of the case, with their rights? */
static int mapsexact(void) {
  char p[64], l[512]; snprintf(p, sizeof p, "/proc/%d/maps", child); FILE *f = fopen(p, "r"); if (!f) die(p);
  int seen = 0, ok = 1;
  while (fgets(l, sizeof l, f)) {
    unsigned long long a, b; char q[8]; if (sscanf(l, "%llx-%llx %7s", &a, &b, q) != 3) { ok = 0; break; }
    if (a == VSYSCALL) continue;
    int prot = (q[0] == 'r' ? PROT_READ : 0) | (q[1] == 'w' ? PROT_WRITE : 0) | (q[2] == 'x' ? PROT_EXEC : 0);
    for (; ok && a < b; a += PAGE) { int i = 0; while (i < npg && pg[i].base != a) i++;
      if (i == npg || pg[i].prot != prot) ok = 0; else seen++; } }
  fclose(f); return ok && seen == npg; }

static int run(const struct CaseHead *h, struct Obs *o) {
  long e; int ok = 0; struct user_fpregs_struct f0, f1; struct user_regs_struct want, got; siginfo_t si;
  begin();
  if (inject(0, SYS_munmap, 0, stub, 0, 0, 0, 0) || inject(0, SYS_munmap, stub + PAGE, USER_TOP - stub - PAGE, 0, 0, 0, 0)) { errno = 0; die("clearing the child"); }
  for (int i = 0; i < npg; i++) {
    e = inject(0, SYS_mmap, pg[i].base, PAGE, pg[i].prot, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
    if (e != (long)pg[i].base) { refuse("the kernel refuses page %#llx (%s)", (unsigned long long)pg[i].base, e < 0 ? strerror(-e) : "other address"); goto done; }
    if (pwrite(memfd, pg[i].data, PAGE, pg[i].base) != (ssize_t)PAGE) die("writing a page"); }
  if (inject(1, SYS_munmap, stub, PAGE, 0, 0, 0, 0)) { errno = 0; die("unmapping the stub"); }
  if (!mapsexact()) { refuse("the child's memory map is not that of the case"); goto done; }

  if (ptrace(PTRACE_GETFPREGS, child, 0, &f0) < 0) die("PTRACE_GETFPREGS");
  memset(f0.xmm_space, 0xa5, sizeof f0.xmm_space);
  if (ptrace(PTRACE_SETFPREGS, child, 0, &f0) < 0 || ptrace(PTRACE_GETFPREGS, child, 0, &f0) < 0) die("PTRACE_SETFPREGS");
  u64 fl = 0x202 | (h->flags & 1) | (h->flags & 2) << 1 | (h->flags & 4) << 2 | (h->flags & 8) << 3 | (h->flags & 16) << 3 | (h->flags & 32) << 6 | (h->df ? DF : 0);
  want = clean; for (int i = 0; i < 16; i++) *slot(&want, i) = h->regs[i];
  want.rip = h->rip; want.eflags = fl; want.orig_rax = -1; want.fs_base = 0; want.gs_base = 0;
  setregs(&want); getregs(&got); got.eflags &= ~0x10000ull;          /* RF, which the last stop may have left */
  if (memcmp(&want, &got, sizeof want)) { refuse("the kernel did not take the registers as given"); goto done; }

  if (ptrace(PTRACE_SINGLESTEP, child, 0, 0) < 0) die("PTRACE_SINGLESTEP");
  o->sig = await(); getregs(&o->r); memset(&si, 0, sizeof si);
  if (ptrace(PTRACE_GETSIGINFO, child, 0, &si) < 0) die("PTRACE_GETSIGINFO");
  if (ptrace(PTRACE_GETFPREGS, child, 0, &f1) < 0) die("PTRACE_GETFPREGS");
  o->code = si.si_code; o->addr = (u64)si.si_addr;
  if (!kindof(o)) goto done;
  /* The frame: x87, MXCSR, xmm, segments, and the system flags. TF and RF belong to the stepping. */
  u64 rest = ~(STATUS_FLAGS | DF | HIDDEN_FLAGS);
  o->frame = !memcmp(&f0, &f1, sizeof f0) && o->r.cs == want.cs && o->r.ss == want.ss && o->r.ds == want.ds && o->r.es == want.es && o->r.fs == want.fs
    && o->r.gs == want.gs && o->r.fs_base == 0 && o->r.gs_base == 0 && ((o->r.eflags ^ fl) & rest) == 0;
  ok = 1;
done:
  return ok; }                                            /* the child is still there, so that memory can be read */

static void readpage(u64 base, u8 *to) { if (pread(memfd, to, PAGE, base) != (ssize_t)PAGE) die("reading a page"); }

#endif

static int cmpage(const void *a, const void *b) { u64 x = ((const struct Pg *)a)->base, y = ((const struct Pg *)b)->base; return x < y ? -1 : x > y; }

static size_t report(char *t, const struct Obs *o) {
  char *s = t; const struct user_regs_struct *r = &o->r; u64 f = r->eflags; static u8 now[PAGE];
#define P(...) (s += sprintf(s, __VA_ARGS__))
  if (o->fault) P("\"status\":\"fault\",\"fault\":\"%s\",\"signal\":%d,\"code\":%d,\"addr\":\"%#llx\"", o->kind, o->sig, o->code, (unsigned long long)o->addr);
  else P("\"status\":\"ok\"");
  P(",\"regs\":{"); for (int i = 0; i < 16; i++) P("%s\"%s\":\"0x%llx\"", i ? "," : "", REG[i], (unsigned long long)*slot((struct user_regs_struct *)r, i));
  P("},\"rip\":\"0x%llx\",\"flags\":%d,\"df\":%s,\"frame\":%s,\"changed\":[", (unsigned long long)r->rip,
    (int)((f & 1) | (f >> 2 & 1) << 1 | (f >> 4 & 1) << 2 | (f >> 6 & 1) << 3 | (f >> 7 & 1) << 4 | (f >> 11 & 1) << 5), f & DF ? "true" : "false", o->frame ? "true" : "false");
  int c = 0;
  for (int i = 0; i < npg; i++) {
    readpage(pg[i].base, now);
    if (memcmp(now, pg[i].data, PAGE)) for (u64 k = 0; k < PAGE; k++) if (now[k] != pg[i].data[k]) {
      if (c == 4096) die("too many changed bytes");
      P("%s[\"0x%llx\",%d]", c++ ? "," : "", (unsigned long long)(pg[i].base + k), now[k]); } }
  P("]"); return s - t; }

static size_t rd(void *p, size_t n, FILE *f) { size_t k = fread(p, 1, n, f); if (k != n && (k || ferror(f))) { errno = 0; die("case file cut short"); } return k; }

static void cpu(void) {
  u32 a, b, c, d, m[13] = {0}; char v[13] = {0}, y[13] = {0};
  __cpuid(0, a, b, c, d); memcpy(v, &b, 4); memcpy(v + 4, &d, 4); memcpy(v + 8, &c, 4);
  for (u32 i = 0; i < 3; i++) __cpuid(0x80000002u + i, m[4*i], m[4*i+1], m[4*i+2], m[4*i+3]);
  __cpuid(1, a, b, c, d); u32 fam = a >> 8 & 15, mod = a >> 4 & 15, step = a & 15;
  if (fam == 6 || fam == 15) mod |= (a >> 16 & 15) << 4;
  if (fam == 15) fam += a >> 20 & 255;
  int hv = c >> 31; if (hv) { __cpuid(0x40000000, a, b, c, d); memcpy(y, &b, 4); memcpy(y + 4, &c, 4); memcpy(y + 8, &d, 4); }
  for (int i = 0; i < 12; i++) if (y[i] && (y[i] < 32 || y[i] > 126 || y[i] == '"' || y[i] == '\\')) y[i] = '?';
  printf("{\"engine\":\"" ENGINE "\",\"vendor\":\"%s\",\"brand\":\"%.48s\",\"family\":%u,\"model\":%u,\"stepping\":%u,\"hypervisor\":%s,\"hypervisor_name\":\"%s\"}\n",
    !strcmp(v, "GenuineIntel") ? "intel" : !strcmp(v, "AuthenticAMD") ? "amd" : v, (char *)m, fam, mod, step, hv ? "true" : "false", y); }

int main(int argc, char **argv) {
  /* glibc registers a restartable-sequence area, which the kernel writes to. The child must not have one. */
  const char *t = getenv("GLIBC_TUNABLES");
  if (!t || !strstr(t, "glibc.pthread.rseq=0")) { setenv("GLIBC_TUNABLES", "glibc.pthread.rseq=0", 1); execv("/proc/self/exe", argv); die("execv"); }
  const char *path = NULL; long part = 0, parts = 1, repeat = 1; int only = 0;
  for (int i = 1; i < argc; i++) {
    if (!strcmp(argv[i], "--cpu")) { cpu(); return 0; }
    else if (!strcmp(argv[i], "--decode")) only = 1;
    else if (!strcmp(argv[i], "--forms") && i + 1 < argc) readforms(argv[++i]);
    else if (!strcmp(argv[i], "--allow") && i + 1 < argc) addform(argv[++i]);
    else if (!strcmp(argv[i], "--part") && i + 1 < argc) { if (sscanf(argv[++i], "%ld/%ld", &part, &parts) != 2) return 2; }
    else if (!strcmp(argv[i], "--repeat") && i + 1 < argc) repeat = atol(argv[++i]);
    else if (argv[i][0] != '-' && !path) path = argv[i];
    else { fprintf(stderr, "unexpected: %s\n", argv[i]); return 2; } }
  if (!nforms || parts < 1 || part < 0 || part >= parts || repeat < 1 || (!path && !only)) { fprintf(stderr, "see the top of runner.c\n"); return 2; }
  if (only) { char l[128]; static u64 zero[16];
    while (fgets(l, sizeof l, stdin)) { u8 b[16]; int n = 0; unsigned x; for (char *p = l; n < 15 && sscanf(p, "%2x", &x) == 1; p += 2) b[n++] = x;
      struct Ins in; if (decode(b, n, zero, 0, &in)) printf("%s\t%d\t%s\n", in.form, in.len, listed(in.form) ? "listed" : "refused"); else printf("-\t0\trefused\n"); }
    return 0; }
  FILE *f = fopen(path, "rb"); if (!f) die(path);
  char magic[8]; if (rd(magic, 8, f) != 8 || memcmp(magic, "XCPU0001", 8)) { errno = 0; die("not a case file"); }
  struct CaseHead h; long k = 0, ran = 0, notrun = 0, unstable = 0; struct timespec a, b; clock_gettime(CLOCK_MONOTONIC, &a);
  for (; rd(&h, sizeof h, f); k++) {
    npg = 0; int many = 0;
    for (int i = 0; i < h.npages; i++) {
      struct PageHead p; struct Over v; if (!rd(&p, sizeof p, f)) { errno = 0; die("case file cut short"); }
      struct Pg *q = &pg[npg]; if (npg == MAXPAGES) { many = 1; q = &pg[MAXPAGES + 1]; } else npg++;
      q->base = p.base; q->extra = 0; q->prot = (p.perm & 1 ? PROT_READ : 0) | (p.perm & 2 ? PROT_WRITE : 0) | (p.perm & 4 ? PROT_EXEC : 0);
      memset(q->data, p.fill, PAGE);
      for (int j = 0; j < p.nover; j++) { if (!rd(&v, sizeof v, f)) { errno = 0; die("case file cut short"); } q->data[v.off & 4095] = v.val; } }
    if (k % parts != part) continue;
    struct Ins in; int go; why[0] = 0; u64 regs[16]; memcpy(regs, h.regs, sizeof regs);     /* h is packed */
    int known = h.nbytes >= 1 && h.nbytes <= 15 && decode(h.bytes, h.nbytes, regs, h.rip, &in);
    if (!known) strcpy(in.form, "-");
    if (h.refuse) go = refuse("the case is not well formed (%s)", h.refuse == 1 ? "a page twice" : h.refuse == 2 ? "length of the bytes" : "flags");
    else if (!known) go = refuse("the bytes are not an instruction of the table");
    else if (!listed(in.form)) go = refuse("the form is not in the list");
    else if (in.len != h.nbytes) go = refuse("the instruction is %d bytes long, the case has %d", in.len, h.nbytes);
    else if (many) go = refuse("more than %d pages", MAXPAGES);
    else go = prepare(&h, &in);
    char id[33]; for (int i = 0; i < 16; i++) sprintf(id + 2 * i, "%02x", h.id[i]);
    qsort(pg, npg, sizeof pg[0], cmpage);
    int lines = 0; size_t len0 = 0;
    for (long r = 0; go && r < repeat; r++) {
      struct Obs o; go = run(&h, &o); size_t n = go ? report(out[lines ? 1 : 0], &o) : 0; end();
      if (!go) break;
      int fresh = !lines || n != len0 || memcmp(out[0], out[1], n);
      if (!lines) len0 = n; else if (!fresh || lines > 1) continue;      /* the first outcome and the first other one */
      printf("{\"id\":\"%s\",\"number\":%llu,\"form\":\"%s\",\"run\":%ld,%s}\n", id, (unsigned long long)h.number, in.form, r, out[lines ? 1 : 0]); lines++; }
    if (!go) { printf("{\"id\":\"%s\",\"number\":%llu,\"form\":\"%s\",\"run\":-1,\"status\":\"not-run\",\"reason\":\"%s\"}\n", id, (unsigned long long)h.number, in.form, why); notrun++; }
    else { ran++; unstable += lines > 1; } }
  if (fflush(stdout) || ferror(stdout)) die("writing the output");
  clock_gettime(CLOCK_MONOTONIC, &b); double s = b.tv_sec - a.tv_sec + (b.tv_nsec - a.tv_nsec) / 1e9;
  fprintf(stderr, "{\"part\":%ld,\"parts\":%ld,\"cases_in_file\":%ld,\"ran\":%ld,\"not_run\":%ld,\"unstable\":%ld,\"repeat\":%ld,\"seconds\":%.3f,\"steps_per_second\":%.0f}\n",
    part, parts, k, ran, notrun, unstable, repeat, s, (ran * repeat) / (s > 0 ? s : 1));
  return 0; }

/* A second way to run a case, for tests only: no ptrace, so that user-mode emulators can run it.
   The child maps the pages next to its own memory, returns from a signal handler into the state of the case with the
   trap flag set, and the next signal handler records the end state. Weaker than the ptrace engine: the child's own
   memory is still mapped, so an access that should fault can hit it, and `frame` is not checked.
   gcc -O2 -DOTHER_ENGINE='"smoke/engine_signal.h"' -o runner-signal runner.c */
#define ENGINE "signal"
struct Ctx { u64 flags, link, ss_sp; int ss_flags, pad; u64 ss_size;
  u64 r8, r9, r10, r11, r12, r13, r14, r15, rdi, rsi, rbp, rbx, rdx, rax, rcx, rsp, rip, eflags; u16 cs, gs, fs, ss; };
struct Shared { int stage, sig, code; u64 addr; struct Ctx c; u8 page[MAXPAGES + 2][PAGE]; };
static struct Shared *sh; static const struct CaseHead *now_h;
static void handler(int sig, siginfo_t *si, void *u) {
  struct Ctx *c = u;
  if (sig == SIGUSR1 && sh->stage == 0) {
    u64 g[16]; memcpy(g, now_h->regs, sizeof g); sh->stage = 1; int f = now_h->flags;
    c->rax = g[0]; c->rcx = g[1]; c->rdx = g[2]; c->rbx = g[3]; c->rsp = g[4]; c->rbp = g[5]; c->rsi = g[6]; c->rdi = g[7];
    c->r8 = g[8]; c->r9 = g[9]; c->r10 = g[10]; c->r11 = g[11]; c->r12 = g[12]; c->r13 = g[13]; c->r14 = g[14]; c->r15 = g[15];
    c->rip = now_h->rip;
    c->eflags = 0x302 | (f & 1) | (f & 2) << 1 | (f & 4) << 2 | (f & 8) << 3 | (f & 16) << 3 | (f & 32) << 6 | (now_h->df ? DF : 0);
    return; }
  __asm__ volatile("cld");
  sh->sig = sig; sh->code = si->si_code; sh->addr = (u64)si->si_addr; sh->c = *c; sh->stage = 2;
  for (int i = 0; i < npg; i++) { mprotect((void *)pg[i].base, PAGE, PROT_READ); const volatile u8 *p = (const volatile u8 *)pg[i].base; for (u64 k = 0; k < PAGE; k++) sh->page[i][k] = p[k]; }
  sh->stage = 3; _exit(0); }

static int run(const struct CaseHead *h, struct Obs *o) {
  if (!sh) { sh = mmap(0, sizeof *sh, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0); if (sh == MAP_FAILED) die("mmap"); }
  memset(sh, 0, offsetof(struct Shared, page)); now_h = h;
  pid_t p = fork(); if (p < 0) die("fork");
  if (p == 0) {
    static u8 stack[65536]; stack_t st = {.ss_sp = stack, .ss_size = sizeof stack}; sigaltstack(&st, 0);
    struct sigaction sa = {.sa_sigaction = handler, .sa_flags = SA_SIGINFO | SA_ONSTACK}; sigfillset(&sa.sa_mask);
    int all[] = {SIGUSR1, SIGTRAP, SIGSEGV, SIGBUS, SIGFPE, SIGILL}; for (int i = 0; i < 6; i++) sigaction(all[i], &sa, 0);
    for (int i = 0; i < npg; i++) {
      if (mmap((void *)pg[i].base, PAGE, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0) != (void *)pg[i].base) _exit(9);
      memcpy((void *)pg[i].base, pg[i].data, PAGE); mprotect((void *)pg[i].base, PAGE, pg[i].prot); }
    raise(SIGUSR1); _exit(8); }
  int st; while (waitpid(p, &st, 0) < 0) if (errno != EINTR) die("waitpid");
  if (sh->stage != 3) return refuse("the signal engine cannot run this case (stage %d, status %#x)", sh->stage, st);
  struct Ctx *c = &sh->c; memset(&o->r, 0, sizeof o->r);
  u64 g[16] = {c->rax, c->rcx, c->rdx, c->rbx, c->rsp, c->rbp, c->rsi, c->rdi, c->r8, c->r9, c->r10, c->r11, c->r12, c->r13, c->r14, c->r15};
  for (int i = 0; i < 16; i++) *slot(&o->r, i) = g[i];
  o->r.rip = c->rip; o->r.eflags = c->eflags; o->sig = sh->sig; o->code = sh->sig == SIGTRAP && sh->code == TRAP_BRKPT ? TRAP_TRACE : sh->code;
  o->addr = sh->addr; o->frame = 1; return kindof(o); }
static void end(void) {}
static void readpage(u64 base, u8 *to) { for (int i = 0; i < npg; i++) if (pg[i].base == base) memcpy(to, sh->page[i], PAGE); }

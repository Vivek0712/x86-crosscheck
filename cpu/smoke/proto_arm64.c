/* arm64 copy of the ptrace steps of runner.c, to check the kernel side of the design (not x86). */
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/ptrace.h>
#include <sys/syscall.h>
#include <sys/uio.h>
#include <sys/user.h>
#include <sys/wait.h>
#include <elf.h>
#include <time.h>
#include <unistd.h>
typedef unsigned long long u64;
#define PAGE 4096ull
#define TOP 0x1000000000000ull
static pid_t child; static u64 stub = 0x7e0000000000ull; static struct user_regs_struct clean;
static void die(const char *s) { perror(s); exit(3); }
static int await(void) { int st; waitpid(child, &st, __WALL); if (!WIFSTOPPED(st)) { printf("ended %#x\n", st); exit(3); } return WSTOPSIG(st); }
static void get(struct user_regs_struct *r) { struct iovec v = {r, sizeof *r}; if (ptrace(PTRACE_GETREGSET, child, NT_PRSTATUS, &v)) die("get"); }
static void set(struct user_regs_struct *r) { struct iovec v = {r, sizeof *r}; if (ptrace(PTRACE_SETREGSET, child, NT_PRSTATUS, &v)) die("set"); }
static long inject(int last, long nr, u64 a, u64 b, u64 c, u64 d, u64 e, u64 f) {
  struct user_regs_struct r = clean; r.pc = stub; r.regs[8] = nr; r.regs[0] = a; r.regs[1] = b; r.regs[2] = c; r.regs[3] = d; r.regs[4] = e; r.regs[5] = f;
  set(&r); if (ptrace(PTRACE_CONT, child, 0, 0)) die("cont"); int s = await(); get(&r);
  if (last ? s != SIGSEGV || r.pc != stub + 4 : s != SIGTRAP || r.pc != stub + 4) { printf("stub: signal %d pc %llx\n", s, (u64)r.pc); exit(3); }
  return r.regs[0]; }
int main(int c, char **v) { (void)c;
  if (!getenv("GLIBC_TUNABLES")) { setenv("GLIBC_TUNABLES", "glibc.pthread.rseq=0", 1); execv("/proc/self/exe", v); }
  struct timespec a, b; clock_gettime(CLOCK_MONOTONIC, &a); int n = 2000;
  for (int i = 0; i < n; i++) {
    child = fork();
    if (!child) { unsigned *p = mmap((void *)stub, PAGE, 3, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0); if ((u64)p != stub) _exit(90);
      p[0] = 0xd4000001; p[1] = 0xd4200000; mprotect(p, PAGE, 5); __builtin___clear_cache((char *)p, (char *)p + 8); ptrace(PTRACE_TRACEME, 0, 0, 0); __asm__("brk 0"); _exit(92); }
    if (await() != SIGTRAP) die("first"); ptrace(PTRACE_SETOPTIONS, child, 0, PTRACE_O_EXITKILL); get(&clean);
    char p[64]; sprintf(p, "/proc/%d/mem", child); int m = open(p, O_RDWR);
    if (inject(0, SYS_munmap, 0, stub, 0, 0, 0, 0) || inject(0, SYS_munmap, stub + PAGE, TOP - stub - PAGE, 0, 0, 0, 0)) die("clear");
    u64 base[4] = {0x20000, 0x21000, 0x30000, 0x401000}; int prot[4] = {3, 1, 0, 5}; char buf[4096], got[4096];
    for (int k = 0; k < 4; k++) { if ((u64)inject(0, SYS_mmap, base[k], PAGE, prot[k], MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0) != base[k]) die("map");
      memset(buf, 0x11 * (k + 1), PAGE); if (k == 3) *(unsigned *)buf = 0xf9000020; /* str x0, [x1] */ if (pwrite(m, buf, PAGE, base[k]) != 4096) die("pwrite"); }
    if (inject(1, SYS_munmap, stub, PAGE, 0, 0, 0, 0)) die("last");
    if (!i) { sprintf(p, "/proc/%d/maps", child); FILE *f = fopen(p, "r"); char l[300]; while (fgets(l, 300, f)) fputs(l, stdout); fclose(f); }
    struct user_regs_struct r = clean; r.pc = 0x401000; r.regs[0] = 0xabcd; r.regs[1] = i & 1 ? 0x900000 : 0x20008; r.sp = 0x1234560; set(&r);
    if (ptrace(PTRACE_SINGLESTEP, child, 0, 0)) die("step"); int s = await(); get(&r); siginfo_t si; ptrace(PTRACE_GETSIGINFO, child, 0, &si);
    if (i < 2) printf("signal %d code %d addr %p pc %llx sp %llx\n", s, si.si_code, si.si_addr, (u64)r.pc, (u64)r.sp);
    for (int k = 0; k < 4; k++) { if (pread(m, got, PAGE, base[k]) != 4096) die("pread"); if (i < 2) printf("page %llx first bytes %02x %02x byte 8 %02x\n", base[k], got[0] & 255, got[1] & 255, got[8] & 255); }
    close(m); kill(child, SIGKILL); int st; while (waitpid(child, &st, __WALL) >= 0 && !WIFSIGNALED(st)); }
  clock_gettime(CLOCK_MONOTONIC, &b); printf("%.0f a second\n", n / (b.tv_sec - a.tv_sec + (b.tv_nsec - a.tv_nsec) / 1e9)); }

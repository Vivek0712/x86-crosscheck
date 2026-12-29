"""Builds the program behind run.sh. Called by run.sh; needs lean and leanc on the PATH.

Compiles the harness files with lean, then the C files of the modules they import (as `lake build` left them in the
two model folders) with leanc, and links them. Prints one line for each stage. Everything goes to build/.
"""
import concurrent.futures, os, pathlib, platform, re, subprocess, sys

W = pathlib.Path(__file__).resolve().parent.parent
X86, KRAKEN = W / "src/rattle-x86-model/x86/lean", W / "src/kraken-f354d1e3"
OWN = ["Common", "DoppioDecode", "RattleSide", "KrakenSide", "Run"]
BUILD = W / "build" / f"{platform.system()}-{platform.machine()}"
THREADS = int(os.environ.get("LEAN_NUM_THREADS", "4"))
ENV = dict(os.environ, LEAN_NUM_THREADS=str(THREADS), LEAN_PATH=os.pathsep.join(
    str(p) for p in [BUILD, X86 / ".lake/build/lib/lean", KRAKEN / ".lake/build/lib/lean"]))
IMPORT = re.compile(r"^(?:public )?(?:meta )?import (?:all )?([\w.]+)", re.M)


def run(command):
    done = subprocess.run([str(c) for c in command], env=ENV, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if done.returncode or done.stdout.strip():
        print(done.stdout, end="")
    if done.returncode:
        sys.exit(f"failed: {' '.join(map(str, command[:6]))} ...")


def place(module):
    """The source and C file of a module, or None for one that comes with Lean."""
    if module in OWN:
        return W / "harness" / f"{module}.lean", BUILD / f"{module}.c"
    path = module.replace(".", "/")
    for root, name in (X86, "X86"), (KRAKEN, "Kraken"):
        if module.split(".")[0] == name:
            return root / f"{path}.lean", root / f".lake/build/ir/{path}.c"
    return None


def closure(module, seen):
    if module in seen or place(module) is None:
        return seen
    seen[module] = place(module)
    for m in IMPORT.findall(seen[module][0].read_text()):
        closure(m, seen)
    return seen


def newer(target, *sources):
    return target.exists() and all(target.stat().st_mtime >= s.stat().st_mtime for s in sources)


def main():
    BUILD.mkdir(parents=True, exist_ok=True)
    modules = closure("Run", {})
    stamp = BUILD / "lean-version"
    version = subprocess.run(["lean", "--version"], capture_output=True, text=True, check=True).stdout
    if not stamp.exists() or stamp.read_text() != version:
        for old in BUILD.glob("*.o*"):
            old.unlink()
        stamp.write_text(version)
    rebuilt = False
    for m in OWN:
        source, c = place(m)
        if rebuilt or not newer(BUILD / f"{m}.olean", source):
            print("lean", m, flush=True)
            run(["lean", "-R", W / "harness", "-o", BUILD / f"{m}.olean", "-i", BUILD / f"{m}.ilean", "-c", c, source])
            rebuilt = True
    missing = [m for m, (_, c) in modules.items() if not c.exists()]
    if missing:
        sys.exit(f"no C file for {missing}; run `lake build` in the model folders first")
    objects = {m: BUILD / f"{m}.o" for m in modules}
    todo = [m for m in modules if not newer(objects[m], modules[m][1])]
    program = BUILD / "crosscheck"
    if todo:
        print(f"leanc {len(todo)} of {len(modules)} modules", flush=True)
        with concurrent.futures.ThreadPoolExecutor(THREADS) as pool:
            list(pool.map(lambda m: run(["leanc", "-c", "-O2", "-DNDEBUG", "-o", objects[m], modules[m][1]]), todo))
    if todo or not newer(program, *objects.values()):
        print("link", flush=True)
        run(["leanc", "-o", program, *objects.values()])
    print(program, flush=True)


main()

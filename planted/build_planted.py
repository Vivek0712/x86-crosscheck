"""Builds build/<system>/planted/planted: both models with every planted error compiled in, each off until it is
turned on for one call. Needs lean and leanc on the PATH, and a build of harness/build_run.py.

The changed files are copies in build/. Nothing under src/ or harness/ is written. All other object files are those of
the unchanged program, so the adapters that run here are the ones under test.
"""
import json, os, pathlib, platform, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

HERE = pathlib.Path(__file__).resolve().parent
W = HERE.parent
sys.path.insert(0, str(HERE))
from patches import PATCHES, CUT, K, X

BASE = W / "build" / f"{platform.system()}-{platform.machine()}"
OUT = BASE / "planted"
SRC = OUT / "src"
PATH = os.pathsep.join(str(p) for p in [OUT / "lib", BASE, W / X / ".lake/build/lib/lean", W / K / ".lake/build/lib/lean"])


def run(cmd, **env):
    r = subprocess.run([str(c) for c in cmd], env=dict(os.environ, LEAN_PATH=PATH, **env), text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if r.returncode:
        print(r.stdout[:6000]); sys.exit(f"failed: {' '.join(map(str, cmd[:4]))} ...")


def patched(rel):
    text = (W / rel).read_text()
    for old, new in PATCHES[rel]:
        if text.count(old) != 1:
            sys.exit(f"{rel}: {text.count(old)} matches for {old[:80]!r}")
        text = text.replace(old, new)
    if rel in CUT:
        a, b = (text.index(x) for x in CUT[rel])
        text = text[:a] + text[b:]
    return text


def one(rel):
    text = patched(rel)
    if rel.startswith("harness/"):
        module, package, options = pathlib.Path(rel).stem, None, {}
    else:
        root, package = (K, "Kraken") if rel.startswith(K) else (X, "x86")
        module = rel[len(root):-5].replace("/", ".")
        options = {"autoImplicit": False, "relaxedAutoImplicit": False} if package == "Kraken" else {"autoImplicit": False}
    f = SRC / (module + ".lean")
    c, o = OUT / (module + ".c"), OUT / (module + ".o")
    if f.exists() and f.read_text() == text and o.exists() and o.stat().st_mtime > f.stat().st_mtime:
        return module
    f.write_text(text)
    setup = SRC / (module + ".json")
    setup.write_text(json.dumps({"name": module, "isModule": True, "importArts": {}, "dynlibs": [], "plugins": [],
                                 "options": options, **({"package": package} if package else {})}))
    print("lean", module, flush=True)
    run(["lean", "--setup", setup, "-o", OUT / (module + ".olean"), "-c", c, f])
    run(["leanc", "-c", "-O2", "-DNDEBUG", "-o", o, c])
    return module


def kraken_side():
    """KrakenSide.lean again, against the changed Semantics.lean: Lean copies parts of the semantics into the adapter's
    own object file, so errors in it would not act otherwise. Its text is unchanged but for its theorems, which are cut
    (they are about the true semantics)."""
    lib, theirs = OUT / "lib/Kraken", W / K / ".lake/build/lib/lean/Kraken"
    (lib / "X64").mkdir(parents=True, exist_ok=True)
    for old in list(lib.iterdir()) + list((lib / "X64").iterdir()):
        if old.is_symlink() or old.is_file():
            old.unlink()
    for f in theirs.iterdir():
        if f.name != "X64":
            (lib / f.name).symlink_to(f)
    for f in (theirs / "X64").iterdir():
        if not f.name.startswith("Semantics."):
            (lib / "X64" / f.name).symlink_to(f)
    for f in OUT.glob("Kraken.X64.Semantics.*"):
        if ".olean" in f.name or ".ir" in f.name:
            (lib / "X64" / f.name[len("Kraken.X64."):]).symlink_to(f)
    text = (W / "harness/KrakenSide.lean").read_text()
    a, b = text.index("/-! ## The leaves are all outcomes -/"), text.index("/-! ## The shared state as Kraken's state -/")
    text = text[:a] + text[b:]
    # Without this option `plantedIs 5` would be worked out once, when the program starts.
    text = text.replace("\nnamespace XCheck.KrakenSide\n", "\nset_option compiler.extract_closed false\nnamespace XCheck.KrakenSide\n", 1)
    (SRC / "KrakenSide.lean").write_text(text)
    run(["lean", "-R", SRC, "-o", OUT / "lib/KrakenSide.olean", "-c", OUT / "KrakenSide.c", SRC / "KrakenSide.lean"])
    run(["leanc", "-c", "-O2", "-DNDEBUG", "-o", OUT / "KrakenSide.o", OUT / "KrakenSide.c"])


def main():
    SRC.mkdir(parents=True, exist_ok=True)
    (OUT / "lib").mkdir(exist_ok=True)
    with ThreadPoolExecutor(3) as pool:
        changed = set(pool.map(one, PATCHES))
    kraken_side()
    changed.add("KrakenSide")
    # Run.lean without its `main`, so that its reader and options can be used here.
    lib = (W / "harness/Run.lean").read_text()
    cut = lib.rindex("def main (args : List String)")
    (SRC / "RunLib.lean").write_text(lib[:cut])
    run(["lean", "-R", SRC, "-o", OUT / "lib/RunLib.olean", "-c", OUT / "RunLib.c", SRC / "RunLib.lean"])
    run(["lean", "-R", HERE, "-c", OUT / "PlantedRun.c", HERE / "PlantedRun.lean"])
    for m in "RunLib", "PlantedRun":
        run(["leanc", "-c", "-O2", "-DNDEBUG", "-o", OUT / f"{m}.o", OUT / f"{m}.c"])
    run(["leanc", "-c", "-O2", "-o", OUT / "hook.o", HERE / "planted.c"])
    same = [o for o in sorted(BASE.glob("*.o")) if o.stem not in changed and o.stem != "Run"]
    objects = same + [OUT / f"{m}.o" for m in sorted(changed)] + [OUT / f"{m}.o" for m in ("RunLib", "PlantedRun", "hook")]
    run(["leanc", "-o", OUT / "planted", *objects])
    print(OUT / "planted")


main()

#!/bin/bash
# Compiles Kraken's side (KrakenSide.lean), prints the axioms of its theorems, and unless called with "build" compiles
# and runs its tests. Needs a built Kraken (lake build Kraken.X64.OmniSemantics). LEAN_BIN may name the folder of lean.
set -euo pipefail
W=$(cd "$(dirname "$0")/.." && pwd)
K=$W/src/kraken-f354d1e3
[ -n "${LEAN_BIN:-}" ] && export PATH=$LEAN_BIN:$PATH
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
export LEAN_PATH=$K/.lake/build/lib/lean:$W/harness
cd "$W/harness"
lean --version
[ Common.olean -nt Common.lean ] || lean -o Common.olean -i Common.ilean Common.lean
[ DoppioDecode.olean -nt DoppioDecode.lean ] || lean -o DoppioDecode.olean -i DoppioDecode.ilean DoppioDecode.lean
lean -o KrakenSide.olean -i KrakenSide.ilean KrakenSide.lean
printf 'import KrakenSide\n#print axioms XCheck.KrakenSide.leaves_exact\n#print axioms XCheck.KrakenSide.regsOut_regsIn\n' | lean --stdin
[ "${1:-}" = build ] && exit 0

# The tests run as a native program; Lean's interpreter is too slow for the full read-back of memory.
O=$W/build/kraken-test
mkdir -p "$O"
modules=$(python3 -I - "$K" <<'P'
import re, sys, pathlib
root, seen = pathlib.Path(sys.argv[1]), []
def visit(m):
    if m in seen or not m.startswith("Kraken."): return
    seen.append(m)
    text = (root / (m.replace(".", "/") + ".lean")).read_text()
    for d in re.findall(r"^(?:public )?(?:meta )?import (?:all )?([\w.]+)", text, re.M): visit(d)
visit("Kraken.X64.OmniSemantics")
print(" ".join(m.replace(".", "/") for m in seen))
P
)
objects=()
for m in Common DoppioDecode KrakenSide KrakenSideTest; do
  lean -c "$O/$m.c" "$m.lean"
  leanc -c -O2 -DNDEBUG -o "$O/$m.o" "$O/$m.c"
  objects+=("$O/$m.o")
done
for m in $modules; do
  o=$O/${m//\//_}.o
  [ "$o" -nt "$K/.lake/build/ir/$m.c" ] || leanc -c -O2 -DNDEBUG -o "$o" "$K/.lake/build/ir/$m.c"
  objects+=("$o")
done
leanc -o "$O/kraken-side-test" "${objects[@]}"
"$O/kraken-side-test" ../notes/FORMS.tsv

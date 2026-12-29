#!/bin/bash
# Compiles harness/Common.lean to harness/Common.olean and prints the axioms of its theorems.
set -euo pipefail
W=$(cd "$(dirname "$0")/.." && pwd)
[ -n "${LEAN_BIN:-}" ] && export PATH=$LEAN_BIN:$PATH
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4} LEAN_PATH=$W/harness
cd "$W/harness"
lean --version
lean -o Common.olean -i Common.ilean Common.lean
printf 'import Common\n#print axioms XCheck.no_hole\n#print axioms XCheck.same_sets\n#print axioms XCheck.nextsWithin_iff\n' | lean --stdin
echo "guards: $(grep -c '^#guard' Common.lean) passed"

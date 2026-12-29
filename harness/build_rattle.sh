#!/bin/bash
# Compiles Rattle's side (RattleSide.lean) and, unless called with "build", runs its tests.
# Needs a built Rattle x86 model. LEAN_BIN may name the folder of the lean program.
set -euo pipefail
W=$(cd "$(dirname "$0")/.." && pwd)
[ -n "${LEAN_BIN:-}" ] && export PATH=$LEAN_BIN:$PATH
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
export LEAN_PATH=$W/src/rattle-x86-model/x86/lean/.lake/build/lib/lean:$W/harness
cd "$W/harness"
lean --version
[ Common.olean -nt Common.lean ] || lean -o Common.olean -i Common.ilean Common.lean
lean -o RattleSide.olean -i RattleSide.ilean RattleSide.lean
printf 'import RattleSide\n#print axioms XCheck.Rattle.outcomes_complete\n#print axioms XCheck.Rattle.walk_sound\n#print axioms XCheck.Rattle.decodeAt_eq\n' | lean --stdin
[ "${1:-}" = build ] || lean --run RattleSideTest.lean

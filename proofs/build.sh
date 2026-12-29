#!/bin/bash
# Compiles the named files of proofs/forms, in the order given, into build/forms.
set -euo pipefail
W=$(cd "$(dirname "$0")/.." && pwd)
[ -n "${LEAN_BIN:-}" ] && export PATH=$LEAN_BIN:$PATH
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
O=$W/build/forms
mkdir -p "$O"
export LEAN_PATH=$O:$W/src/rattle-x86-model/x86/lean/.lake/build/lib/lean:$W/src/kraken-f354d1e3/.lake/build/lib/lean:$W/harness
for m in "$@"; do
  lean -o "$O/$m.olean" -i "$O/$m.ilean" "$W/proofs/forms/$m.lean"
done

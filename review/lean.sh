#!/bin/bash
# lean.sh FILE.lean   compiles a reviewer's file against the built proofs. LEAN_BIN names the folder of lean.
W=$(cd "$(dirname "$0")/.." && pwd); [ -n "${LEAN_BIN:-}" ] && export PATH=$LEAN_BIN:$PATH
export LEAN_NUM_THREADS=4 LEAN_PATH=$W/build/forms:$W/src/rattle-x86-model/x86/lean/.lake/build/lib/lean:$W/src/kraken-f354d1e3/.lake/build/lib/lean:$W/harness
exec lean "$1"

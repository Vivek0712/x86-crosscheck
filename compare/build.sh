#!/bin/bash
# Builds compare/DecodeAll.lean into build/<system>/decode_all, with the objects that run.sh has made.
# Prints the path of the program. LEAN_BIN may name the folder of the lean program.
set -euo pipefail
W=$(cd "$(dirname "$0")/.." && pwd)
[ -n "${LEAN_BIN:-}" ] && export PATH=$LEAN_BIN:$PATH
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
python3 -I "$W/harness/build_run.py" >&2
B=$W/build/$(uname -s)-$(uname -m)
export LEAN_PATH=$B:$W/src/rattle-x86-model/x86/lean/.lake/build/lib/lean:$W/src/kraken-f354d1e3/.lake/build/lib/lean
if [ ! "$B/decode_all" -nt "$W/compare/DecodeAll.lean" ] || [ ! "$B/decode_all" -nt "$B/crosscheck" ]; then
  mkdir -p "$B/compare"
  lean -c "$B/compare/DecodeAll.c" "$W/compare/DecodeAll.lean" >&2
  leanc -c -O2 -DNDEBUG -o "$B/compare/DecodeAll.o" "$B/compare/DecodeAll.c"
  objects=()
  for o in "$B"/*.o; do [ "${o##*/}" = Run.o ] || objects+=("$o"); done
  leanc -o "$B/decode_all" "${objects[@]}" "$B/compare/DecodeAll.o"
fi
echo "$B/decode_all"

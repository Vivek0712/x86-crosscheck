#!/bin/bash
# Runs Kraken and Rattle on cases, one JSON object on a line, and writes one result on a line for each vendor.
#   ./run.sh cases.jsonl --out results/mine.jsonl
#   ./run.sh --bytes "48 01 d8" --state '{"regs":{"rax":"0x5","rbx":"0x7"}}'
# Without arguments it lists the options. The first call builds the program (about a minute).
# LEAN_BIN may name the folder of the lean program.
set -euo pipefail
W=$(cd "$(dirname "$0")" && pwd)
[ -n "${LEAN_BIN:-}" ] && export PATH=$LEAN_BIN:$PATH
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
log=$(python3 -I "$W/harness/build_run.py") || { echo "$log" >&2; exit 1; }
[ "$(wc -l <<<"$log")" -eq 1 ] || echo "$log" >&2
exec "$(tail -1 <<<"$log")" "$@"

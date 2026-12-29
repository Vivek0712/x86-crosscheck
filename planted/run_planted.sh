#!/bin/bash
# Runs the planted errors of notes/PLANTED.tsv and writes results/planted/. Needs lean on the path (or LEAN_BIN) and
# Doppio's program for the cases of compare/gen_sweep.py: DOPPIO_BIN=FILE. Work files go to build/planted-work.
# SETS="corners rsp-base" runs only some of the case sets and adds to the log.
# planted/curve.py is run apart: python3 planted/curve.py --cases 300 --seeds 5
set -euo pipefail
W=$(cd "$(dirname "$0")/.." && pwd)
[ -n "${LEAN_BIN:-}" ] && export PATH=$LEAN_BIN:$PATH
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
B=$W/build/$(uname -s)-$(uname -m); P=$W/build/planted-work; O=$W/results/planted
mkdir -p "$P" "$O"
cd "$W"
[ -n "${SKIP_BUILD:-}" ] || { python3 -I harness/build_run.py; python3 planted/build_planted.py; }

# 1. This folder's own cases.
python3 planted/gen.py --cases 100 --seed 1 --out "$P/own.jsonl"
# 2. The cases of the two generators in compare/, smaller than in their own runs.
python3 compare/gen_corners.py --count 200 2>/dev/null | grep -v '"stratum":"shape"' > "$P/corners.jsonl"
python3 compare/gen_sweep.py --main 100 --grid 100 --other 60 --h5 60 --strata main,divide,unmapped,bsr-zero,rip,rights,noncanonical > "$P/sweep.jsonl"
# Without the stratum shape: each error would run its long enumeration again (the first try was stopped there).
# 3. push of memory addressed by rsp, which the first run could not reach (notes/PLANTED-LOCK.txt).
python3 planted/gen.py --cases 300 --seed 1 --forms "pushq m64" --rsp-base --out "$P/rsp-base.jsonl"

[ -n "${SETS:-}" ] || : > "$O/log.txt"
say() { echo "$*" | tee -a "$O/log.txt"; }
for s in ${SETS:-own own-fast sweep corners rsp-base}; do
  fast=; [ $s = own-fast ] && fast=--fast
  c=$P/${s%-fast}.jsonl
  say "== $s: $(wc -l < "$c" | tr -d ' ') cases, sha256 $(shasum -a 256 "$c" | cut -d' ' -f1)"
  "$B/crosscheck" $fast --out "$P/$s.out" "$c" 2>/dev/null
  if [ $s = own ]; then
    "$B/crosscheck" --out "$P/$s.again" "$c" 2>/dev/null
    cmp "$P/$s.out" "$P/$s.again" && say "the unchanged program again: byte-identical, sha256 $(shasum -a 256 "$P/$s.out" | cut -d' ' -f1)"
    rm "$P/$s.again"
  fi
  "$B/planted/planted" $fast "$c" > "$P/$s.pl"
  python3 planted/report.py "$P/$s.pl" --unchanged "$P/$s.out" --tsv "$O/$s.tsv" | tee -a "$O/log.txt"
  python3 planted/masked.py "$s" | tee -a "$O/log.txt"
  [ $s != own ] || python3 planted/by_form.py "$P/own.pl" "$O/one-bit-by-form.csv" | tee -a "$O/log.txt"
done
python3 planted/summary.py | tee -a "$O/log.txt"
say "end $(date -u +%Y-%m-%dT%H:%M:%SZ)"

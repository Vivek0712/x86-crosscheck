#!/bin/bash
# Checks the proofs of proofs/forms from nothing: compiles every file with the kernel, prints the axioms of every theorem
# to build/forms/axioms.tsv, and checks that no encoding of the checker binary without a memory operand is left out.
#
#   proofs/check.sh            all, some minutes with 3 files at a time
#   JOBS=1 proofs/check.sh     one file at a time, for a machine with little memory
#
# Needs Lean 4.37.0 (`lean` on the path, or its folder in LEAN_BIN), Python 3, the two models built in src/, and
# harness/DoppioDecode.olean (harness/build_common.sh).
set -euo pipefail
W=$(cd "$(dirname "$0")/.." && pwd)
P=$W/proofs/forms
O=$W/build/forms
[ -n "${LEAN_BIN:-}" ] && export PATH=$LEAN_BIN:$PATH
JOBS=${JOBS:-3}
START=$SECONDS
step() { echo "[$((SECONDS - START)) s] $*"; }

lean --version | grep -q "version 4.37.0" || { echo "FAIL: needs Lean 4.37.0, found: $(lean --version)"; exit 1; }

# Words that would weaken a proof. The audit below would find an axiom too; this finds a kernel check switched off.
if grep -nE '\b(sorry|admit|native_decide|bv_decide|skipKernelTC|implemented_by|unsafe|addDeclWithoutChecking)\b|^ *axiom ' \
    "$P"/*.lean | grep -v '^[^:]*Audit.lean:'; then
  echo "FAIL: a forbidden word in the sources"; exit 1
fi

rm -rf "$O"; mkdir -p "$O/log"
step "framework and main theorem"
"$W/proofs/build.sh" Spec Wp Flags Regs Basic Arith Moves Shifts MulDiv Covered States
step "differences, false statements"
"$W/proofs/build.sh" Differences Bytes
step "forms from bytes, $JOBS at a time"
printf '%s\n' FormsOne FormsImm FormsTwo1 FormsTwo2 FormsTwo3 FormsTwo4 FormsTwo5 FormsAddress |
  LEAN_NUM_THREADS=1 xargs -P "$JOBS" -I{} sh -c '"$1" "$2" > "$3/$2.txt" 2>&1 || { cat "$3/$2.txt"; echo "FAIL: $2"; exit 255; }' \
    sh "$W/proofs/build.sh" {} "$O/log"
step "axioms"
"$W/proofs/build.sh" Audit > "$O/axioms.txt" || { cut -c1-300 "$O/axioms.txt" | tail -20; echo "FAIL: audit"; exit 1; }
tail -1 "$O/axioms.txt" | grep -q "^AUDIT OK" || { echo "FAIL: the audit did not finish"; exit 1; }
grep '	' "$O/axioms.txt" > "$O/axioms.tsv"
step "encodings of the binary, STATUS.csv"
python3 "$P/form_encodings.py"
# Every theorem that STATUS.csv names is one that the audit saw.
python3 -c '
import csv, sys
seen = {l.split("\t")[1].removeprefix("XForms.") for l in open(sys.argv[1])}
gone = [r["theorem"] for r in csv.DictReader(open(sys.argv[2])) if r["theorem"] and r["theorem"] not in seen]
sys.exit("FAIL: not proved: " + ", ".join(gone) if gone else 0)' "$O/axioms.tsv" "$P/STATUS.csv"
echo "axioms used: $(cut -f3 "$O/axioms.tsv" | tr ',' '\n' | sed 's/ //g' | sort -u | grep . | tr '\n' ' ')"
echo "PASS: $(tail -1 "$O/axioms.txt" | sed 's/AUDIT OK: //'), $((SECONDS - START)) s"

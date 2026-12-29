#!/bin/bash
# make-bundle.sh OUT.tar.gz CASES.jsonl[.gz] [RECORDS.jsonl[.gz]]
# Packs what job-cpu.sh needs. RECORDS are the lines of `run.sh --full CASES`; without them the job only observes.
set -euo pipefail
out=$(cd "$(dirname "$1")" && pwd)/$(basename "$1"); here=$(cd "$(dirname "$0")" && pwd)
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
pack() { case $1 in *.gz) cp "$1" "$2" ;; *) gzip -nc "$1" > "$2" ;; esac; }
pack "$2" "$t/cases.jsonl.gz"; [ $# -lt 3 ] || pack "$3" "$t/records.jsonl.gz"
mkdir "$t/smoke"; cp "$here"/{runner.c,cases.py,judge.py,controls.py,README.md} "$t/"; cp "$here/smoke/engine_signal.h" "$t/smoke/"
cp "$here/../notes/FORMS.tsv" "$t/"
cd "$t"; sum() { if command -v sha256sum >/dev/null; then sha256sum "$@"; else shasum -a 256 "$@"; fi; }
find . -type f ! -name SHA256SUMS | LC_ALL=C sort | while read -r f; do sum "$f"; done > SHA256SUMS
COPYFILE_DISABLE=1 tar --no-xattrs -czf "$out" ./*
sum "$out"

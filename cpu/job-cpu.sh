#!/bin/bash
# Fresh Ubuntu 24.04 machine, x86-64: runs the project's cases on this processor. Results in /work/out.
# Needs one input, made by make-bundle.sh: BUNDLE_URL (a link) or BUNDLE (a file on this machine).
# Order: record the machine, build, controls, and only if every control passes, the cases and the judge.
# summary.txt ends with "DONE" or "STOPPED: reason". REPEAT (2): runs of each case. LIMIT (2400): seconds for the cases.
set -uo pipefail
export HOME=/root LC_ALL=C.UTF-8 PYTHONDONTWRITEBYTECODE=1
R=${WORK:-/work}; O=$R/out; S=$O/summary.txt; mkdir -p "$O"; cd "$R" || exit 1
say() { echo "$@" | tee -a "$S"; }
stop() { say "STOPPED: $*"; exit 1; }
step() { local n=$1; shift; local t=$SECONDS; "$@" > "$O/$n.log" 2>&1; local rc=$?; say "$n rc=$rc seconds=$((SECONDS - t))"; return $rc; }
say "started $(date -u +%FT%TZ)"

step apt bash -c 'apt-get update -q && DEBIAN_FRONTEND=noninteractive apt-get install -y -q gcc libc6-dev python3 curl' || stop "packages"
[ -n "${BUNDLE:-}" ] || { BUNDLE=$R/bundle.tar.gz; step fetch curl -fsSL --retry 5 -o "$BUNDLE" "$BUNDLE_URL" || stop "no bundle"; }
say "bundle sha256 $(sha256sum < "$BUNDLE" | cut -d' ' -f1)"
rm -rf cpu; mkdir cpu; tar -xzf "$BUNDLE" -C cpu --no-same-owner || stop "the bundle does not unpack"
cd cpu; step hashes sha256sum -c SHA256SUMS || stop "a file of the bundle is not as listed"; cp SHA256SUMS "$O/"

machine() {
  uname -a; cat /etc/os-release /proc/cmdline; echo "virtualisation: $(systemd-detect-virt 2>/dev/null)"
  cat /sys/class/dmi/id/{sys_vendor,product_name} 2>/dev/null
  grep -m1 microcode /proc/cpuinfo; echo "different microcode versions: $(grep microcode /proc/cpuinfo | sort -u | wc -l)"
  grep -H . /proc/sys/vm/mmap_min_addr /proc/sys/kernel/yama/ptrace_scope /sys/devices/system/cpu/vulnerabilities/* 2>/dev/null
  gcc --version | head -1; ldd --version | head -1; python3 --version; }
machine > "$O/machine.txt" 2>&1; lscpu > "$O/lscpu.txt"; cp /proc/cpuinfo "$O/cpuinfo.txt"
[ "$(uname -m)" = x86_64 ] || stop "not an x86-64 machine"
say "$(uname -r), $(grep -m1 'Model name' "$O/lscpu.txt" | tr -s ' '), $(grep -m1 microcode /proc/cpuinfo | tr -s '\t ' ' ')"

step build gcc -O2 -Wall -o runner runner.c || stop "the runner does not build"
step build-signal gcc -O2 -Wall '-DOTHER_ENGINE="smoke/engine_signal.h"' -o runner-signal runner.c
./runner --cpu > "$O/cpu.json" || stop "cpuid"; say "$(cat "$O/cpu.json")"
sha256sum runner runner-signal > "$O/built.sha256" 2>/dev/null

step controls python3 controls.py ./runner --forms FORMS.tsv --work "$O/controls" || { tail -5 "$O/controls.log" | cut -c1-1500 >> "$S"; stop "a control failed"; }
say "$(tail -1 "$O/controls.log")"
# A second way to run the same tests, without ptrace. It is reported, and it stops nothing.
[ -x runner-signal ] && step controls-signal python3 controls.py ./runner-signal --forms FORMS.tsv --work "$O/controls-signal"

step convert python3 cases.py cases.jsonl.gz cases.bin || stop "the cases cannot be read"
say "$(cat "$O/convert.log")"
N=$(nproc); REPEAT=${REPEAT:-2}; LIMIT=${LIMIT:-2400}
step speed ./runner --forms FORMS.tsv --repeat "$REPEAT" --part 0/50 cases.bin || stop "the runner failed on a fiftieth of the cases"
say "one fiftieth of the cases on one processor thread: $(tail -1 "$O/speed.log")"; tail -1 "$O/speed.log" > "$O/speed.json"; rm "$O/speed.log"

part() { timeout "$LIMIT" ./runner --forms FORMS.tsv --repeat "$REPEAT" --part "$1/$N" cases.bin 2> "$O/run-$1.json" | gzip -1 > "$O/obs-$1.jsonl.gz"; }
t=$SECONDS; pids=(); for ((i = 0; i < N; i++)); do part $i & pids+=($!); done
bad=0; for p in "${pids[@]}"; do wait "$p" || bad=1; done
say "cases rc=$bad seconds=$((SECONDS - t)) parts=$N"; for ((i = 0; i < N; i++)); do say "$(cat "$O/run-$i.json")"; done
[ $bad = 0 ] || stop "a part of the run failed or took longer than $LIMIT seconds"
step count python3 -c '
import glob, json, sys
want = json.load(open(sys.argv[1] + "/convert.log"))["different_cases"]
got = [json.load(open(f)) for f in glob.glob(sys.argv[1] + "/run-*.json")]
n = sum(g["ran"] + g["not_run"] for g in got)
print(want, n); sys.exit(n != want or any(g["cases_in_file"] != want for g in got))' "$O" || stop "some cases are missing"

if [ -f records.jsonl.gz ]; then
  step judge python3 judge.py --cpu "$O/cpu.json" --obs "$O"/obs-*.jsonl.gz --records records.jsonl.gz --forms FORMS.tsv --out "$O/judged" || stop "the judge (status 1: a planted error was missed or the inputs were refused; 2: no records for this vendor)"
  say "$(python3 -c 'import json,sys; d=json.load(open(sys.argv[1])); d["forms_never_judged"]=len(d["forms_never_judged"]); print(json.dumps(d))' "$O/judged/summary.json")"
else say "no records in the bundle: observations only, judge them later"; fi
( cd "$O" && find . -type f ! -name summary.txt ! -name OUT.sha256 -print0 | sort -z | xargs -0 sha256sum > OUT.sha256 )
say "finished $(date -u +%FT%TZ) after $SECONDS seconds"
say "DONE"

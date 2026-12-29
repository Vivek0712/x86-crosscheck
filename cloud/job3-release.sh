#!/bin/bash
# Fresh x86-64 machine: build both models and the harness, then
#   1. processor run: about 170,000 seeded cases on this processor, judged against both models;
#   2. with 4 or more threads, the release sweep: 10,000 random cases for each form, all memory read back.
set -uo pipefail
export HOME=/root LC_ALL=C.UTF-8; R=/work; mkdir -p $R/out $R/repo; cd $R; O=$R/out/summary.txt
say() { echo "$@" | tee -a $O; }
try() { local n=$1; shift; local t=$SECONDS; ( set -e; "$@" ) > $R/out/$n.log 2>&1; local rc=$?; say "$n rc=$rc seconds=$((SECONDS-t))"; return $rc; }
step() { try "$@" || { say "STOPPED: $1"; exit 1; }; }
say "started $(date -u +%FT%TZ) $(lscpu | grep -m1 'Model name' | tr -s ' ') $(nproc) threads"
step apt bash -c 'apt-get update -q && DEBIAN_FRONTEND=noninteractive apt-get install -y -q zstd git python3 build-essential'
get_lean() { curl -fsSL --retry 3 -o l.tar.zst https://github.com/leanprover/lean4/releases/download/v4.37.0/lean-4.37.0-linux.tar.zst; echo "7b808df6098591a7f3ce1d473e7a6d55043683fc9fb35242db744ce871f25a43  l.tar.zst" | sha256sum -c; mkdir lean; tar --zstd -xf l.tar.zst -C lean --strip-components=1; rm l.tar.zst; }
step lean4370 get_lean
bundle() { curl -fsSL --retry 3 -o b.tgz "$BUNDLE_URL"; sha256sum b.tgz; tar -xzf b.tgz -C repo; }
step bundle bundle
export PATH=$R/lean/bin:$PATH LEAN_NUM_THREADS=$(nproc); cd repo
step fetch scripts/fetch-models.sh
rattle() { cd src/rattle-x86-model/x86/lean; lake build X86.Model X86.Exec.Run X86.Chip.Standing X86.Proofs.Encode.RoundTrip X86.Proofs.Instances; }
kraken() { cd src/kraken-f354d1e3; lake build Kraken.X64.OmniSemantics; }
step build-rattle rattle; step build-kraken kraken
step harness-tests bash -c 'harness/build_common.sh && harness/build_kraken.sh && harness/build_rattle.sh'
step first-run ./run.sh --bytes "48 01 d8" --state '{"regs":{"rax":"0x5","rbx":"0x7"}}'
step decoders bash -c 'python3 compare/decode_all.py; cp results/decode_all_summary.json /work/out/'
cases() { python3 compare/gen_sweep.py --seed 20261230 --main 500 --strata main,divide,unmapped,bsr-zero,rip,rights > c.jsonl; wc -l c.jsonl; sha256sum c.jsonl
  local n=$(nproc) k pids=(); for ((k=0;k<n;k++)); do awk -v n=$n -v k=$k 'NR%n==k' c.jsonl > c.$k; LEAN_NUM_THREADS=1 ./run.sh --full --out r.$k c.$k & pids+=($!); done
  for k in "${pids[@]}"; do wait $k; done; cat r.? | gzip -1 > records.jsonl.gz; rm r.? c.?; gzip -1 c.jsonl; ls -la *.gz; cpu/make-bundle.sh /work/cpu.tar.gz c.jsonl.gz records.jsonl.gz; }
step cpu-cases cases
mkdir -p /work/p; try processor env WORK=/work/p BUNDLE=/work/cpu.tar.gz bash cpu/job-cpu.sh; tail -4 /work/p/out/summary.txt | tee -a $O
rm -rf /work/p/out/obs-*; cp -r /work/p/out $R/out/processor; rm -f records.jsonl.gz /work/cpu.tar.gz
if [ $(nproc) -ge 4 ]; then
  step sweep python3 compare/sweep.py --name release --jobs $(nproc) --read-all --main 10000
  step tables python3 compare/sweep_table.py release
  mkdir -p $R/out/release; cp results/release/run.json results/sweep_*.csv results/sweep_*.json* $R/out/release/
  zcat results/release/part-*.gz | grep -v '"group":"same"' | gzip -9 > $R/out/release/not-same.jsonl.gz
fi
say "finished $(date -u +%FT%TZ) after $SECONDS seconds"; say DONE

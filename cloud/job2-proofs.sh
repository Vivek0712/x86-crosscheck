#!/bin/bash
# Fresh machine: fetch both models, build them on Lean 4.37.0, and check every proof from nothing.
set -uo pipefail
export HOME=/root; R=/work; mkdir -p $R/out $R/repo; cd $R; O=$R/out/summary.txt
say() { echo "$@" | tee -a $O; }
step() { local n=$1; shift; local t=$(date +%s); ( set -e; "$@" ) > $R/out/$n.log 2>&1; local rc=$?; say "$n rc=$rc seconds=$(( $(date +%s)-t ))"; [ $rc = 0 ] || { say "STOPPED: $n"; exit 1; }; }
say "started $(date -u +%FT%TZ) $(lscpu | grep -m1 'Model name' | tr -s ' ') $(nproc) threads"
step apt bash -c 'apt-get update -q && DEBIAN_FRONTEND=noninteractive apt-get install -y -q zstd git python3 build-essential'
get_lean() { curl -fsSL --retry 3 -o l.tar.zst https://github.com/leanprover/lean4/releases/download/v4.37.0/lean-4.37.0-linux.tar.zst; echo "7b808df6098591a7f3ce1d473e7a6d55043683fc9fb35242db744ce871f25a43  l.tar.zst" | sha256sum -c; mkdir lean; tar --zstd -xf l.tar.zst -C lean --strip-components=1; rm l.tar.zst; }
step lean4370 get_lean
bundle() { curl -fsSL --retry 3 -o b.tgz "$BUNDLE_URL"; sha256sum b.tgz; tar -xzf b.tgz -C repo; }
step bundle bundle
export PATH=$R/lean/bin:$PATH; cd repo
step fetch scripts/fetch-models.sh
rattle() { cd src/rattle-x86-model/x86/lean; lake build X86.Model X86.Chip.Standing X86.Proofs.Encode.RoundTrip X86.Proofs.Instances; }
kraken() { cd src/kraken-f354d1e3; lake build Kraken.X64.OmniSemantics; }
decode() { cd harness; LEAN_PATH=../src/kraken-f354d1e3/.lake/build/lib/lean lean -o DoppioDecode.olean -i DoppioDecode.ilean DoppioDecode.lean; test -s DoppioDecode.olean; }
step build-rattle rattle; step build-kraken kraken; step doppio-decoder decode
step proofs env JOBS=3 proofs/check.sh
say "$(tail -2 $R/out/proofs.log)"; cp build/forms/axioms.tsv $R/out/ ; sha256sum proofs/forms/*.lean proofs/*.sh > $R/out/sources.sha256
say "finished $(date -u +%FT%TZ)"; say DONE

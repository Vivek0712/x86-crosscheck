#!/bin/bash
# Fresh machine: build both models from public sources. Rattle on Lean 4.33.1 (its own version) and 4.37.0.
set -uo pipefail
export HOME=/root; R=/work; mkdir -p $R/out; cd $R; O=$R/out/summary.txt
say() { echo "$@" | tee -a $O; }
step() { local n=$1; shift; local t=$(date +%s); ( "$@" ) > $R/out/$n.log 2>&1; local rc=$?; say "$n rc=$rc seconds=$(( $(date +%s)-t ))"; return $rc; }
say "started $(date -u +%FT%TZ)"; lscpu > out/lscpu.txt; say "$(grep -m1 'Model name' out/lscpu.txt)"
step apt bash -c 'apt-get update -q && DEBIAN_FRONTEND=noninteractive apt-get install -y -q zstd git build-essential python3'
get() { curl -fsSL --retry 3 -o $1.tar.zst "https://github.com/leanprover/lean4/releases/download/v$1/lean-$1-linux.tar.zst" && echo "$2  $1.tar.zst" | sha256sum -c && mkdir -p lean-$1 && tar --zstd -xf $1.tar.zst -C lean-$1 --strip-components=1 && rm $1.tar.zst; }
step lean4331 get 4.33.1 890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
step lean4370 get 4.37.0 7b808df6098591a7f3ce1d473e7a6d55043683fc9fb35242db744ce871f25a43
step clone-rattle bash -c 'git clone -q https://github.com/anthropics/rattle rattle && git -C rattle checkout -q 3237c1496bb7566637d2bacf51c67d8c984d4e56 && git -C rattle rev-parse HEAD'
step clone-doppio bash -c 'git clone -q https://github.com/leanprover/doppio doppio && git -C doppio checkout -q 83734e6 && git -C doppio rev-parse HEAD'
cp -r rattle rattle-437; find rattle-437 doppio/kraken -name lean-toolchain -delete
b() { export PATH=/work/lean-$1/bin:$PATH; cd $2 && lean --version && shift 2 && lake build "$@"; }
step rattle-on-4.33.1 b 4.33.1 $R/rattle/x86-model/x86/lean
step rattle-on-4.37.0 b 4.37.0 $R/rattle-437/x86-model/x86/lean
step kraken-on-4.37.0 b 4.37.0 $R/doppio/kraken/f354d1e3 Kraken.X64.OmniSemantics
cp doppio/Doppio/Bytes/Decode.lean DoppioDecode.lean
curl -fsSL -o Pilot.lean "$PILOT_URL"
pilot() { export PATH=/work/lean-4.37.0/bin:$PATH LEAN_PATH=$R/rattle-437/x86-model/x86/lean/.lake/build/lib/lean:$R/doppio/kraken/f354d1e3/.lake/build/lib/lean:$R; lean -o DoppioDecode.olean DoppioDecode.lean && lean Pilot.lean; }
step pilot pilot
say "finished $(date -u +%FT%TZ)"

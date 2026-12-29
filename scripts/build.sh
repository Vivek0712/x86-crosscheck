#!/bin/bash
# Builds both models and the harness. Run scripts/fetch-models.sh first. Needs Lean 4.37.0 (`lean` on the path, or its
# folder in LEAN_BIN), a C compiler and about 5 minutes.
set -euo pipefail
W=$(cd "$(dirname "$0")/.." && pwd)
[ -n "${LEAN_BIN:-}" ] && export PATH=$LEAN_BIN:$PATH
lean --version | grep -q "version 4.37.0" || { echo "needs Lean 4.37.0, found: $(lean --version 2>&1 | head -1)"; exit 1; }
( cd "$W/src/rattle-x86-model/x86/lean" && lake build X86.Model X86.Exec.Run X86.Chip.Standing X86.Proofs.Encode.RoundTrip X86.Proofs.Instances )
( cd "$W/src/kraken-f354d1e3" && lake build Kraken.X64.OmniSemantics )
"$W/harness/build_common.sh"; "$W/harness/build_kraken.sh"; "$W/harness/build_rattle.sh"
echo "built"

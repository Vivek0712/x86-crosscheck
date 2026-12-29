#!/bin/bash
# Makes the cases of compare/corners.py again and counts the corner classes in its records (results/corners/raw-*.jsonl.gz).
# Checks first that the cases are the ones in results/corners/manifest.json.
set -euo pipefail
W=$(cd "$(dirname "$0")/.." && pwd); T=$W/build/planted-work; mkdir -p "$T"; args=()
for i in 0 1 2 3; do
  python3 "$W/compare/gen_corners.py" --part $i/4 --out "$T/cc-$i.jsonl" 2>/dev/null
  grep -q "$(shasum -a 256 "$T/cc-$i.jsonl" | cut -d' ' -f1)" "$W/results/corners/manifest.json" || { echo "other cases than in the manifest"; exit 1; }
  gunzip -c "$W/results/corners/raw-$i.jsonl.gz" > "$T/cr-$i.jsonl"
  args+=("$T/cc-$i.jsonl" "$T/cr-$i.jsonl")
done
python3 "$W/bench/corner_classes.py" corners "${args[@]}"
rm "$T"/c[cr]-?.jsonl

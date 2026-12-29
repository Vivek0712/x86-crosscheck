#!/usr/bin/env bash
# Fetch both models at the pinned commits into src/. Nothing from either project is copied into this repository.
set -euo pipefail
cd "$(dirname "$0")/.."
RATTLE=3237c1496bb7566637d2bacf51c67d8c984d4e56
DOPPIO=83734e6c1ea9fd9afcfa489e7d4fb64cebf7ac47
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
mkdir -p src
if [ ! -d src/rattle-x86-model ]; then
  git clone -q https://github.com/anthropics/rattle "$tmp/rattle"; git -C "$tmp/rattle" checkout -q "$RATTLE"
  # the model's decode tables are links into third_party/, so copy with links followed
  cp -RL "$tmp/rattle/x86-model" src/rattle-x86-model
fi
if [ ! -d src/kraken-f354d1e3 ] || [ ! -f src/doppio/checker/bin/doppio ]; then
  git clone -q https://github.com/leanprover/doppio "$tmp/doppio"; git -C "$tmp/doppio" checkout -q "$DOPPIO"
  [ -d src/kraken-f354d1e3 ] || cp -R "$tmp/doppio/kraken/f354d1e3" src/kraken-f354d1e3
  # Doppio's program: the source of the instruction forms and of half the encodings. It is read, never run.
  mkdir -p src/doppio/checker/bin; cp "$tmp/doppio/checker/bin/doppio" src/doppio/checker/bin/doppio
fi
# the exact program that Doppio's theorem is about
sum=$(python3 -c 'import hashlib;print(hashlib.sha256(open("src/doppio/checker/bin/doppio","rb").read()).hexdigest())')
[ "$sum" = ad803a392c206e5ace44983dac0fac5e2b6b59371b280e47b41e69c58fa17bfa ] || { echo "Doppio program has another hash: $sum" >&2; exit 1; }
# both are built with one Lean version, 4.37.0
find src -name lean-toolchain -delete
echo "src/ ready: Rattle ${RATTLE:0:8}, Kraken f354d1e3 (from Doppio ${DOPPIO:0:8})"

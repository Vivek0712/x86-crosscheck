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
if [ ! -d src/kraken-f354d1e3 ]; then
  git clone -q https://github.com/leanprover/doppio "$tmp/doppio"; git -C "$tmp/doppio" checkout -q "$DOPPIO"
  cp -R "$tmp/doppio/kraken/f354d1e3" src/kraken-f354d1e3
fi
# both are built with one Lean version, 4.37.0
find src -name lean-toolchain -delete
echo "src/ ready: Rattle ${RATTLE:0:8}, Kraken f354d1e3 (from Doppio ${DOPPIO:0:8})"

#!/bin/sh
# Put the page in the folder given as the first argument.
set -eu
cd "$(dirname "$0")"
cargo build --release --target wasm32-unknown-unknown
mkdir -p "$1"
cp -R page/. ../examples/pakistan-gas-2026.csv ../examples/governments-1990.csv "$1"/
cp "${CARGO_TARGET_DIR:-target}/wasm32-unknown-unknown/release/quits_web.wasm" "$1/quits.wasm"
cp ../examples/pakistan-gas-2026.svg "$1/pakistan/debts.svg"

# A browser may keep an old file next to a new one, so each address changes with what it holds.
# The order matters: a file is stamped before the files that name it.
cd "$1"
for f in quits.wasm kit.js quits.css quits.js swaps/swaps.js; do
  v=$(sha256sum "$f" | cut -c1-10)
  sed -i "s|\"/quits/$f\"|\"/quits/$f?v=$v\"|" kit.js quits.js swaps/swaps.js index.html swaps/index.html pakistan/index.html
done

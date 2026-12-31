#!/bin/sh
# Put the page in the folder given as the first argument.
set -eu
cd "$(dirname "$0")"
cargo build --release --target wasm32-unknown-unknown
mkdir -p "$1"
cp -R page/. ../examples/pakistan-gas-2026.csv ../examples/governments-1990.csv "$1"/
cp "${CARGO_TARGET_DIR:-target}/wasm32-unknown-unknown/release/quits_web.wasm" "$1/quits.wasm"
cp ../examples/pakistan-gas-2026.svg "$1/pakistan/debts.svg"

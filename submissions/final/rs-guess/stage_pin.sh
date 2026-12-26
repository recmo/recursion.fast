#!/usr/bin/env bash
# Prepare the shortened fold kernel and the release's service adapters.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
pin=$(realpath "${PACKED674_STAGE:?set PACKED674_STAGE to the packed release}")
out=$(realpath "${1:?build directory}")
mkdir "$out/pin"
python3 -B "$src/stage_opening.py" --kernel "$out/pin/src"
cp -R "$pin/src/crates/r3core/examples" "$out/pin/src/crates/r3core/"
cp "$pin/src/crates/fs6/src/transcript.rs" "$out/pin/src/crates/fs6/src/transcript.rs"
mkdir -p "$out/pin/submissions/final/lean"
cp submissions/final/lean/Lvm6TowerBridge.lean "$out/pin/submissions/final/lean/"

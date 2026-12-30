#!/usr/bin/env bash
# Run in the Nix dev shell with the staged certificate on LEAN_PATH.
set -euo pipefail
: "${LEAN_PATH:?use the staged certificate tree}"
src=$(cd "$(dirname "$0")" && pwd)
out=$(realpath -m "${1:?new scratch directory}")
mkdir "$out"
export LEAN_PATH="$out:$LEAN_PATH"
unset WHIR_REVEAL
ps -eo pid,etime,rss,comm --sort=-rss | head || true
cd "$src"
lean -j1 -s524288 -o "$out/Matrix.olean" Matrix.lean
lean -j1 -s524288 Checks.lean
lean -j1 -s524288 Fuel.lean > "$out/fuel"
cd "$out"
python3 -B "$src/tune.py"
if [[ -n ${JOINT_DIR:-} ]]; then
    python3 -B "$src/trace_check.py" "$JOINT_DIR"
    deps="$JOINT_DIR/full/target/release/deps"
    libs=("$deps"/libkeccak256-*.rlib)
    rustc --edition=2024 -O -C panic=abort -L "dependency=$deps" \
        --extern "keccak256=${libs[0]}" "$src/checkpoints.rs" -o checkpoints
    ./checkpoints "$JOINT_DIR/76/joint.trace"
    ./checkpoints "$JOINT_DIR/76/joint.trace" 97
fi

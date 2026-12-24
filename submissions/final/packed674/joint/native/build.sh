#!/usr/bin/env bash
set -euo pipefail
j=submissions/final/packed674/joint
stage=${PACKED674_STAGE:-.lake/674work/native-agent/release}
out=${1:?output directory}
ex=$stage/src/crates/r3typed/examples
mkdir -p "$ex/joint_stack" "$out"
cp "$j/native"/{main,stack,typed,claims,audit}.rs "$j/rows.rs" "$stage/src/crates/r3core/examples/packed674"/{format,keccak}.rs "$ex/joint_stack/"
python3 -B "$j/native/placement.py" "$stage/submissions/final/lean/Lvm6NodeBView.lean" > "$ex/joint_stack/moves.rs"
python3 -B "$j/native/tau.py" "$stage/submissions/final/lean/Lvm6TowerBridge.lean" > "$ex/joint_stack/tau.rs"
ps -eo pid,etime,rss,comm --sort=-rss | head
RUSTFLAGS="-C target-cpu=x86-64-v2 -C opt-level=2" cargo build --offline \
    --manifest-path "$stage/src/Cargo.toml" --target-dir "$stage/target-portable" \
    --release --example joint_stack -p r3typed --features p17 -j1
cp "$stage/target-portable/release/examples/joint_stack" "$out/"

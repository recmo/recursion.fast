#!/usr/bin/env bash
set -euo pipefail
p=submissions/final/packed674/joint
stage=${PACKED674_STAGE:-.lake/674work/native-agent/release}
out=${1:?output directory}
ex=$stage/src/crates/r3core/examples
mkdir -p "$ex/joint_rows" "$out"
cp "$p/rows_main.rs" "$ex/joint_rows/main.rs"
cp "$p/rows.rs" "$ex/packed674"/{format,keccak}.rs "$ex/joint_rows/"
ps -eo pid,etime,rss,comm --sort=-rss | head
RUSTFLAGS="-C target-cpu=x86-64-v2 -C opt-level=2" cargo build --offline \
    --manifest-path "$stage/src/Cargo.toml" --target-dir "$stage/target-portable" \
    --release --example joint_rows -p r3core --features p17 -j2
cp "$stage/target-portable/release/examples/joint_rows" "$out/"

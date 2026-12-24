#!/usr/bin/env bash
# Usage: typed-sum-check.sh OUT --fixture
#        typed-sum-check.sh OUT MATRIX SIGNED
set -euo pipefail
u=submissions/final/packed674/unified
out=$(realpath -m "${1:?output directory}")
crates=$(realpath "${PACKED674_STAGE:-.lake/674work/native-agent/release}/src/crates")
mkdir -p "$out/src"
cp "$u/terminal/"{stack,typed,typed_sum,sponge}.rs "$u/rows.rs" "$crates/r3core/examples/packed674"/{format,keccak}.rs "$out/src/"
cp "$u/terminal/typed_sum_check.rs" "$out/src/main.rs"
python3 -B "$u/../joint/native/tau.py" "$crates/../../submissions/final/lean/Lvm6TowerBridge.lean" > "$out/src/tau.rs"
cat > "$out/Cargo.toml" <<EOF2
[package]
name = "unified_terminal_sum"
version = "0.1.0"
edition = "2024"
[dependencies]
fs6 = { path = "$crates/fs6", features = ["p17"] }
verifier = { path = "$crates/verifier" }
keccak256 = { path = "$crates/keccak256" }
primitives = { package = "experimental_primitives", path = "$crates/primitives" }
parallel = { package = "experimental_parallel", path = "$crates/parallel" }
[profile.release]
panic = "abort"
EOF2
ps -eo pid,etime,rss,comm --sort=-rss | head
RUSTFLAGS="-C target-cpu=x86-64-v2 -C opt-level=2" cargo run --offline \
    --manifest-path "$out/Cargo.toml" --release -j1 -- "$out" "${@:2}"

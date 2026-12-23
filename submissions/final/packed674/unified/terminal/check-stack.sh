#!/usr/bin/env bash
# Optional second argument is a signed unified file from the service driver.
set -euo pipefail
u=submissions/final/packed674/unified
out=$(realpath -m "${1:?output directory}")
crates=$(realpath "${PACKED674_STAGE:-.lake/674work/native-agent/release}/src/crates")
mkdir -p "$out/src"
cp "$u/terminal/stack.rs" "$u/rows.rs" "$crates/r3core/examples/packed674"/{format,keccak}.rs "$out/src/"
cp "$u/terminal/check_stack.rs" "$out/src/main.rs"
python3 -B "$u/native/stage.py" "$crates/r3core" "$out/fixtures"
cp "$out/fixtures/lengths.txt" "$out/src/"
cp "$u/terminal/"{sponge,check_sponge,sponge_gkr}.rs "$out/src/"
python3 -B "$u/../joint/native/tau.py" "$crates/../../submissions/final/lean/Lvm6TowerBridge.lean" > "$out/src/tau.rs"
cat > "$out/Cargo.toml" <<EOF2
[package]
name = "unified_stack"
version = "0.1.0"
edition = "2024"
[features]
weights = []
gkr = []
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
export RUSTFLAGS="-C target-cpu=x86-64-v2 -C opt-level=2"
common=(--offline --manifest-path "$out/Cargo.toml" --release -j1)
if [[ ${CHECK_GKR:-0} == 1 ]]; then
    export RUSTFLAGS="${GKR_RUSTFLAGS:--C target-cpu=x86-64-v2 -C target-feature=+pclmulqdq -C opt-level=2}"
    GKR_DIR="$out" cargo run "${common[@]}" --features gkr -- "${@:2}"
elif [[ ${CHECK_SPONGE:-0} == 1 ]]; then
    cargo run "${common[@]}" --features weights -- "${@:2}"
else
    cargo run "${common[@]}" -- "${@:2}"
fi

#!/usr/bin/env bash
# Usage: check-open.sh DIR [MATRIX SIGNED_J]
set -euo pipefail
u=submissions/final/packed674/unified
out=$(realpath -m "${1:?build and output directory}")
crates=$(realpath "${PACKED674_STAGE:-.lake/674work/native-agent/release}/src/crates")
mkdir -p "$out/src"
cp "$u/rows.rs" "$crates/r3core/examples/packed674"/{format,keccak}.rs "$out/src/"
cp "$u/terminal/open_check.rs" "$out/src/main.rs"
python3 -B "$u/terminal/stage_open.py" "$crates" "$out/src/terminal"
cat > "$out/Cargo.toml" <<EOF2
[package]
name = "unified_terminal_open"
version = "0.1.0"
edition = "2024"
[dependencies]
r3core = { path = "$crates/r3core", features = ["p17"] }
fs6 = { path = "$crates/fs6", features = ["p17"] }
verifier = { path = "$crates/verifier" }
keccak256 = { path = "$crates/keccak256" }
primitives = { package = "experimental_primitives", path = "$crates/primitives" }
parallel = { package = "experimental_parallel", path = "$crates/parallel" }
[profile.release]
panic = "abort"
EOF2
ps -eo pid,etime,rss,comm --sort=-rss | head
args=(--front "$out/front.bin")
if [[ $# -gt 1 ]]; then args=("$2" "${3:?signed intermediate}" "$out"); fi
RUSTFLAGS="${OPEN_FLAGS:--C target-cpu=x86-64-v2 -C target-feature=+pclmulqdq -C opt-level=2}" cargo run --offline \
    --manifest-path "$out/Cargo.toml" --release -j1 -- "${args[@]}"
check=()
if [[ $# -gt 1 ]]; then check=(--trace); fi
python3 -B "$u/terminal/check_front.py" "$crates/r3core/examples/packed674/slots.rs" "$out" "${check[@]}"

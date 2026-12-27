#!/usr/bin/env bash
# Run from the repo root. Compile both kernels with the same hardware field backend.
set -euo pipefail
out=$(realpath -m "${1:?fresh output directory}")
mkdir "$out"
source submissions/final/packed674/unified/terminal/cpu.sh
if [[ $flags != *" vpclmulqdq "* ]]; then
    echo "The AVX2 F128x8 backend requires VPCLMULQDQ." >&2
    exit 1
fi
if [[ $tier == v3 ]]; then RUSTFLAGS+=" -C target-feature=+vpclmulqdq"; fi
src=submissions/final/prover-src/crates/keccak_gkr/src/four_checkpoint.rs
git show "7059e2f:$src" > "$out/old.rs"
cp "$src" "$out/new.rs"
# Isolate PositionTables from the rest of the GKR implementation.
for version in old new; do
    sed -i '/^\/\/\/ A Boolean table/,$d' "$out/$version.rs"
done
cp submissions/final/rs-guess/bench_positions.rs "$out/main.rs"
cat > "$out/Cargo.toml" <<TOML
[package]
name = "bench_positions"
version = "0.1.0"
edition = "2024"
[[bin]]
name = "bench_positions"
path = "main.rs"
[dependencies]
primitives = { package = "experimental_primitives", path = "$PWD/submissions/final/prover-src/crates/primitives" }
verifier = { path = "$PWD/submissions/final/prover-src/crates/verifier" }
TOML
ps -eo pid,etime,rss,comm --sort=-rss | head
cargo build --manifest-path "$out/Cargo.toml" --offline --release -j1
"$out/target/release/bench_positions"

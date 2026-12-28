#!/usr/bin/env bash
# Run in the Nix dev shell. Build only the standalone reduction test and its dependencies.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
out=$(realpath -m "${1:?fresh output directory}")
mkdir "$out"
crates="$(realpath "$src/../../prover-src/crates")"
cp "$src/check_reduction.rs" "$out/main.rs"
sed -n '/^fn eq(/,/^}/p; /^fn weighted_pair(/,/^}/p' "$src/acc.rs" > "$out/acc.rs"
sed -n '/^fn mix(/,/^}/p' "$src/../shared_native/mod.rs" > "$out/sponge.rs"
sed -n '/^fn active(/,/^}/p; /^\/\/ Compute the coefficients/,/^pub(crate) struct Layer {/{ /^pub(crate) struct Layer {/!p; }' \
    "$src/../shared_native/sponge.rs" >> "$out/sponge.rs"
cat > "$out/Cargo.toml" <<TOML
[package]
name = "check_reduction"
version = "0.1.0"
edition = "2024"
[[bin]]
name = "check_reduction"
path = "main.rs"
[dependencies]
primitives = { package = "experimental_primitives", path = "$crates/primitives" }
parallel = { package = "experimental_parallel", path = "$crates/parallel" }
TOML
ps -eo pid,etime,rss,comm --sort=-rss | head
RUSTFLAGS="${RUSTFLAGS:--C target-cpu=native}" \
    cargo run --manifest-path "$out/Cargo.toml" --offline --release -j1

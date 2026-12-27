#!/usr/bin/env bash
# Run from the repository root with an eight-core affinity mask.
set -euo pipefail
out=$(realpath -m "${1:?fresh output directory}")
mkdir "$out"
source submissions/final/packed674/unified/terminal/cpu.sh
src=submissions/final/prover-src/crates/r3sponge/src/prove.rs
git show "7059e2f:$src" | sed -n '/^pub fn y_virt(/,/^}/p; /^pub fn virtual_y(/,/^}/p' > "$out/old.rs"
sed -n '/^pub fn y_virt(/,/^}/p; /^pub fn virtual_y(/,/^}/p' "$src" > "$out/new.rs"
cp submissions/final/rs-guess/bench_virtual.rs "$out/main.rs"
crates="$PWD/submissions/final/prover-src/crates"
cat > "$out/Cargo.toml" <<TOML
[package]
name = "bench_virtual"
version = "0.1.0"
edition = "2024"
[[bin]]
name = "bench_virtual"
path = "main.rs"
[dependencies]
primitives = { package = "experimental_primitives", path = "$crates/primitives" }
parallel = { package = "experimental_parallel", path = "$crates/parallel" }
r3core = { path = "$crates/r3core", features = ["p17"] }
TOML
ps -eo pid,etime,rss,comm --sort=-rss | head
cargo build --manifest-path "$out/Cargo.toml" --offline --release -j1
"$out/target/release/bench_virtual"

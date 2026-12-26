#!/usr/bin/env bash
# Run from the repository root in nix develop. Use a fresh output directory.
set -euo pipefail
p=submissions/final/packed674
here=$(dirname "$(realpath "$0")")
out=$(realpath -m "${1:?output directory}")
mkdir "$out"
mkdir "$out/kernel"
git archive 3d5149fbee10d5ccc9f4071c217c8fde5c576aea submissions/final/prover-src |
    tar --strip-components=3 -C "$out/kernel" -x
python3 -B "$p/stage_kernel.py" "$out/kernel"
sed -i '/^\[dependencies\]/a keccak256.workspace = true' "$out/kernel/crates/r3core/Cargo.toml"
python3 -B "$here/stage.py" "$out/kernel/crates" "$out/bench"
export RUSTFLAGS="${RUSTFLAGS:--C target-cpu=x86-64-v2 -C target-feature=+pclmulqdq -C opt-level=2}"
ps -eo pid,etime,rss,comm --sort=-rss | head -10 || true
cargo build --offline --release -j1 --manifest-path "$out/bench/Cargo.toml"
exe=$out/bench/target/release/bench_l0
"$exe" "$out"
python3 -B "$here/stage.py" "$out/kernel/crates" "$out/bench" --baseline
cargo build --offline --release -j1 --manifest-path "$out/bench/Cargo.toml"
"$exe" "$out"
"$exe" | tee "$out/bench.csv"

#!/usr/bin/env bash
# Use an existing bench.sh directory for the two real intermediate traces.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
base=$(realpath "${MASTER_NATIVE:?absolute staged master release path}")
child=$(realpath "${JOINT_DIR:?directory from bench.sh}")
out=$(realpath -m "${1:?new benchmark directory}")
mkdir "$out"
export CARGO_TARGET_DIR="$out/target" RUSTFLAGS="-C target-cpu=native"
unset OPENING_FIXTURE CHECK_PROJECTION
load_check() { ps -eo pid,etime,rss,comm --sort=-rss | head || true; }
for profile in six five; do
    load_check
    flags=()
    if [[ $profile == six ]]; then flags+=(--control); fi
    python3 -B "$src/five.py" "$base" "$out/$profile" "${flags[@]}"
    cargo build --offline -j1 --release --manifest-path "$out/$profile/Cargo.toml"
done
for seed in {739391..739396}; do
    for profile in six five; do
        load_check
        fixture=76
        if [[ $profile == six ]]; then fixture=master; fi
        export OUTPUT_DIR="$out/$profile-$seed"
        mkdir "$OUTPUT_DIR"
        "$out/target/release/bench_$profile" "$child/$fixture" "$seed" 2>&1 | tee "$OUTPUT_DIR/log"
        "$out/target/release/bench_$profile" --read "$OUTPUT_DIR/trial.bin"
    done
done
python3 -B "$src/paired.py" "$out" > "$out/paired.csv"

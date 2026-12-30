#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
base=$(realpath "${MASTER_NATIVE:?absolute staged master release path}")
out=$(realpath -m "${1:?new benchmark directory}")
mkdir "$out"
export CARGO_TARGET_DIR="$out/target" RUSTFLAGS="-C target-cpu=native"
for profile in short444 short434 full444 full434 shortpaid fullpaid; do
    ps -eo pid,etime,rss,comm --sort=-rss | head || true
    python3 -B "$src/fixed.py" "$base" "$out/$profile" "$profile"
    cargo build --offline -j1 --release --manifest-path "$out/$profile/Cargo.toml"
    for seed in {739391..739393}; do
        export OPENING_FIXTURE="$out/$profile/$seed"
        mkdir "$OPENING_FIXTURE"
        "$out/target/release/bench_$profile" "$seed" 2>&1 | tee "$OPENING_FIXTURE/log"
    done
done
python3 -B "$src/fixed_report.py" "$out" > "$out/fixed.csv"

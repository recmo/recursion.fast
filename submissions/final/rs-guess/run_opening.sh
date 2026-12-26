#!/usr/bin/env bash
# Isolated full-domain opening with deterministic input and a local test oracle.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
source "$src/../packed674/unified/terminal/cpu.sh"
out=$(realpath -m "${1:?new output directory}")
args=()
case ${2:-14} in 11) args+=(--baseline) ;; 14) ;; *) exit 2 ;; esac
python3 -B "$src/stage_opening.py" "$out" "${args[@]}"
export CHECK_PROJECTION="$out/projection.bin"
export CARGO_TARGET_DIR="$out/target" OPENING_FIXTURE="$out"
flags=(--offline --release -j1 --manifest-path "$out/bench/Cargo.toml")
ps -eo pid,etime,rss,comm --sort=-rss | head || true
cargo test "${flags[@]}" transport_boundaries
cargo build "${flags[@]}"
ps -eo pid,etime,rss,comm --sort=-rss | head || true
"$out/target/release/bench_l0"

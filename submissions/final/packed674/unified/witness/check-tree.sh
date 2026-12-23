#!/usr/bin/env bash
# Build the full-output tree kernel against the native stage without
# changing the dependency flags of the other reduction crates.
set -euo pipefail
u=submissions/final/packed674/unified
out=$(realpath -m "${3:?output directory}")
bash "$u/witness/stage.sh" "$out" "${4:-tree}"
bin=unified_tree
if [[ ${4:-tree} == joint ]]; then bin=unified_joint; fi
ps -eo pid,etime,rss,comm --sort=-rss | head
RUSTFLAGS="-C target-cpu=x86-64-v2 -C opt-level=2" cargo build --offline \
    --manifest-path "$out/Cargo.toml" --release -j1
if [[ ${BUILD_ONLY:-0} != 1 ]]; then
    "${CARGO_TARGET_DIR:-$out/target}/release/$bin" "${1:?stream directory}" "${2:?fresh 4 MiB data}" "$out" "${@:4}"
fi

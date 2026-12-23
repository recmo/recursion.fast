#!/usr/bin/env bash
# Build the isolated intermediate proof driver used by the local replay test.
set -euo pipefail
u=submissions/final/packed674/unified
stage=$(realpath "${PACKED674_STAGE:-.lake/674work/native-agent/release}")
out=$(realpath -m "${1:?driver build directory}")
bash "$u/witness/stage.sh" "$out" joint
sed -i 's/^name = "unified_joint"/name = "unified_service"/' "$out/Cargo.toml"
cp "$u/driver.rs" "$out/src/main.rs"
cp "$stage/src/crates/r3core/examples/packed674/service.rs" "$out/src/"
ps -eo pid,etime,rss,comm --sort=-rss | head
static=()
if [[ -n ${GLIBC_STATIC_LIB:-} ]]; then static=(-L "native=$GLIBC_STATIC_LIB"); fi
RUSTFLAGS="-C target-cpu=x86-64-v2 -C opt-level=2 -C target-feature=+crt-static" \
    cargo rustc --offline --manifest-path "$out/Cargo.toml" --release -j1 -- "${static[@]}"

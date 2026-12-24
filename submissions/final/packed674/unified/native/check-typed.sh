#!/usr/bin/env bash
set -euo pipefail
u=submissions/final/packed674/unified
stage=${PACKED674_STAGE:-.lake/674work/native-agent/release}
ex="$stage/src/crates/r3typed/examples/unified_typed"
mkdir -p "$ex"
cp "$u"/native/typed_check.rs "$ex/main.rs"
cp "$u"/native/typed.rs "$u"/witness/witness.rs "$u"/{checkpoint,rows}.rs "$stage/src/crates/r3core/examples/packed674"/{format,keccak}.rs "$ex/"
ps -eo pid,etime,rss,comm --sort=-rss | head
RUSTFLAGS="-C target-cpu=x86-64-v2 -C opt-level=2" cargo build --offline \
    --manifest-path "$stage/src/Cargo.toml" --target-dir "$stage/target-portable" \
    --release --example unified_typed -p r3typed --features p17 -j1
"$stage/target-portable/release/examples/unified_typed" "${1:?stream directory}" "${2:?fresh 4 MiB data}" "${3:?output directory}"

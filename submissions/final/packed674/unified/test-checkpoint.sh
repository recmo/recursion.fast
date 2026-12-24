#!/usr/bin/env bash
# The first two signed outputs provide fixtures under the same real key.
set -euo pipefail
export RF_CHECKPOINT_FIXTURE="$(realpath "${1:?stream directory}")"
stage=${PACKED674_STAGE:-.lake/674work/native-agent/release}
ex=$stage/src/crates/r3core/examples
mkdir -p "$ex/handoff674"
cp submissions/final/packed674/unified/{main,checkpoint,rows}.rs "$ex/handoff674/"
cp "$ex/packed674"/{format,keccak,service}.rs "$ex/handoff674/"
(cd submissions/final/packed674/unified && python3 -B -c "from layout import UNIFIED; print(*UNIFIED.wire()[1], sep=chr(10))") > "$ex/handoff674/lengths.txt"
ps -eo pid,etime,rss,comm --sort=-rss | head
RUSTFLAGS="-C target-cpu=x86-64-v2 -C opt-level=2" cargo test --offline \
    --manifest-path "$stage/src/Cargo.toml" --target-dir "$stage/target-portable" --release \
    --example handoff674 -p r3core --features p17 -j1

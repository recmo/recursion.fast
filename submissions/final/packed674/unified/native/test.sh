#!/usr/bin/env bash
set -euo pipefail
here=$(dirname "$0")
stage=${PACKED674_STAGE:-.lake/674work/native-agent/release}
core=$stage/src/crates/r3core
python3 -B "$here/stage.py" "$core" "$core/examples/unified674"
ps -eo pid,etime,rss,comm --sort=-rss | head
RUSTFLAGS="-C target-cpu=x86-64-v2 -C opt-level=2" cargo test --offline \
  --manifest-path "$stage/src/Cargo.toml" --target-dir "$stage/target-portable" \
  --release --example unified674 -p r3core --features p17 -j1 -- --test-threads=1 "$@"

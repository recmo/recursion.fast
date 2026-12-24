#!/usr/bin/env bash
# Run after build.sh and capture.sh. This test never invokes the scorer.
set -euo pipefail
p=submissions/final/packed674
stage=.lake/674work
export P674_STACK="$stage/capture/work/stack.bin" POINT_CLAIM=1
oracle=${1:-service/target/release/rf-oracle}
test -x "$oracle"
test "$(wc -c <"$P674_STACK")" -eq 16777216
test "$(wc -c <"$stage/capture/work/header.bin")" -eq 840
sha256sum "$P674_STACK" "$stage/capture/work/header.bin"
python3 "$p/replay.py" "$oracle" 681
bash "$p/check_tree.sh" "$stage/local.bin.signed" 681
python3 "$p/front.py" "$stage/local.bin"

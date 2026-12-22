#!/usr/bin/env bash
# Requires the pinned archive from build.sh and a signed PCS fixture from replay.py.
set -euo pipefail
p=submissions/final/packed674
stage=.lake/674work
fixture=${1:-"$stage/local.bin.signed"}
test -s "$fixture"
if [[ -z "${LEAN_PATH:-}" ]]; then
    export LEAN_PATH="$(lake env printenv LEAN_PATH)"
fi
ps -eo pid,etime,rss,comm --sort=-rss | head || true
python3 "$p/compile_front.py" --jobs 2 PackedFront >"$stage/check-tree.log" || {
    grep FAIL "$stage/check-tree.log" || true
    exit 1
}
export LEAN_PATH="$stage/profile120/olean:$LEAN_PATH"
python3 "$p/basis.py" >"$stage/BasisCheck.lean"
lean -j2 "$stage/BasisCheck.lean"
CHECK_PROJECTION="$stage/test.projection" LVM_THREADS=4 "$stage/src/target/release/examples/packed674" "${2:-676}" "$fixture"
lean -j2 --run "$p/TreeReplay.lean" "$fixture" "$stage/test.projection" "${POINT_CLAIM:-}"

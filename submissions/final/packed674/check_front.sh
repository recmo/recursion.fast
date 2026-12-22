#!/usr/bin/env bash
# Incremental development checks. No harness or submission paths are replaced.
set -euo pipefail
p=submissions/final/packed674
stage=.lake/674work
if [[ -z "${LEAN_PATH:-}" ]]; then
    export LEAN_PATH="$(lake env printenv LEAN_PATH)"
fi
ps -eo pid,etime,rss,comm --sort=-rss | head || true
python3 "$p/compile_front.py" --jobs "${LEAN_JOBS:-2}" Solution PackedVerifier PackedDot PackedDecode PackedTensor > "$stage/checked-front.log" || {
    grep FAIL "$stage/checked-front.log" || true
    exit 1
}
export LEAN_PATH="$stage/profile120/olean:$LEAN_PATH"
lean -j2 "$p/CheckBase.lean"
FRONT_FIXTURE="$stage/front.bin" "$stage/src/target/release/examples/packed674"
lean -j2 --run "$p/FrontTest.lean" "$stage/front.bin"

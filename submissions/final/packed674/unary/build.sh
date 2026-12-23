#!/usr/bin/env bash
# Development binary for the input to the unary prover. No packed opening.
set -euo pipefail
p=submissions/final/packed674
stage=${PACKED674_STAGE:-.lake/674work/native-agent/release}
base=$stage/submissions/final/prover
out=.lake/674work/unary
if [[ ! -f $base/prover-v2.s ]]; then
    PACKED674_STAGE="$stage" PACKED674_PREPARE_ONLY=1 bash "$p/build.sh"
fi
python3 -B "$p/unary/inner.py" "$base" "$out"
static=()
if [[ -n "${GLIBC_STATIC_LIB:-}" ]]; then static=(-L"$GLIBC_STATIC_LIB"); fi
ps -eo pid,etime,rss,comm --sort=-rss | head
gcc "${static[@]}" -static -pthread -O2 "$base"/{dispatch,qblob,qblob_leaf}.s \
    "$out"/prover-{v2,v4,v4p}.s -o "$out/inner" -lm

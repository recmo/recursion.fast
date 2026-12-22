#!/usr/bin/env bash
# Development test fixture only, entirely separate from the scored assembly.
set -euo pipefail
p=submissions/final/packed674
stage="$PWD/.lake/674work"
src="$stage/submissions/final/prover"
out="$stage/capture"
mkdir -p "$out/work"
ps -eo pid,etime,rss,comm --sort=-rss | head || true
python3 "$p/capture.py" "$src/prover-v2.s" "$out/v2.s"
static=()
if [[ -n "${GLIBC_STATIC_LIB:-}" ]]; then static=(-L"$GLIBC_STATIC_LIB"); fi
gcc "${static[@]}" -static -O2 -pthread "$src/dispatch.s" "$src"/prover-v4*.s "$src"/qblob*.s "$out/v2.s" "$p/capture.c" -o "$out/probe" -lm
bwrap --unshare-all --die-with-parent --new-session --proc /proc --dev /dev \
    --ro-bind "$out/probe" /probe --bind "$out/work" /work --chdir /work \
    --clearenv --setenv LVM_THREADS 8 --setenv LVM_CPU v2 --setenv LVM6_FORCE_B_LAST 1 \
    -- /probe test-16steps /work 3 3
test -s "$out/work/stack.bin"

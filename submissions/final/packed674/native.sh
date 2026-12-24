#!/usr/bin/env bash
# Development test fixture only, entirely separate from the scored assembly.
set -euo pipefail
p=submissions/final/packed674
stage=$(realpath "${PACKED674_STAGE:-.lake/674work}")
src="$stage/submissions/final/prover"
out="$stage/native"
mkdir -p "$out/work"
cp "$stage"/capture/work/{stack,header}.bin "$out/work/"
if [[ "${1:-}" != --cached ]]; then
    P674_SEED="$out/work" "$stage/src/target/release/examples/packed674"
else
    for input in left.signed right.signed seed.bin statements leaf acc acc_tail; do test -s "$out/work/$input"; done
fi
ps -eo pid,etime,rss,comm --sort=-rss | head || true
python3 "$p/native.py" "$src/prover-v2.s" "$out/v2.s" "$@"
static=()
if [[ -n "${GLIBC_STATIC_LIB:-}" ]]; then static=(-L"$GLIBC_STATIC_LIB"); fi
gcc "${static[@]}" -static -O2 -pthread "$src/dispatch.s" "$src"/prover-v4*.s "$src"/qblob*.s "$out/v2.s" "$p/native.c" -o "$out/probe" -lm
bwrap --unshare-all --die-with-parent --new-session --proc /proc --dev /dev \
    --ro-bind "$out/probe" /probe --bind "$out/work" /work --chdir /work \
    --clearenv --setenv LVM_THREADS 8 --setenv LVM_CPU v2 --setenv LVM6_FORCE_B_LAST 1 \
    -- /probe test-16steps /work 3 3
test -s "$out/work/front.body"
P674_FRONT="$out/work" "$stage/src/target/release/examples/packed674"
P674_PROVE="$out/work" "$stage/src/target/release/examples/packed674"
if [[ -z "${LEAN_PATH:-}" ]]; then export LEAN_PATH="$(lake env printenv LEAN_PATH)"; fi
LEAN_PATH="$stage/split:$stage/fast120/olean:$stage/profile120/olean:$LEAN_PATH" \
    lean -j2 --run "$p/NativeReplay.lean" "$out/work" --full --dispatch

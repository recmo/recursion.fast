#!/usr/bin/env bash
# Package the unchanged recursive tiers, witness sender and unified terminal
# driver. Usage: package-native.sh BUILD MATRIX ENTRY [HANDOFF.S] [STEP]
set -euo pipefail
u=submissions/final/packed674/unified
t=$u/terminal
stage=$(realpath "${PACKED674_STAGE:-.lake/674work/native-agent/release}")
build=$(realpath -m "${1:?build directory}")
matrix=$(realpath "${2:?compact terminal matrix}")
entry=$(realpath -m "${3:?entry directory}")
step=${5:-15}
mkdir -p "$build"
if [[ -n ${4:-} ]]; then
    handoff=$(realpath "$4")
else
    bash "$u/build.sh" "$build/checkpoint" "$step"
    handoff="$build/checkpoint/handoff.s"
fi
tiers=(portable accelerated)
options=()
if [[ ${UNIFIED_WIRE:-} == fast* ]]; then
    tiers=(accelerated)
    options=(--single-terminal)
fi
if [[ ${LINK_PREBUILT:-0} != 1 ]]; then
    for tier in "${tiers[@]}"; do
        FINAL_ASM="$tier" bash "$t/build-final.sh" "$build/asm-$tier" "$matrix"
    done
fi
python3 -B "$t/assemble_final.py" "$stage/submissions/final/prover" \
    "$handoff" "$build" "$entry/prover" --step "$step" "${options[@]}"
if [[ ${UNIFIED_WIRE:-} == fast* ]]; then
    python3 -B "$t/cpu_floor.py" "$entry/prover" "${UNIFIED_CPU:-v4}"
fi
ps -eo pid,etime,rss,comm --sort=-rss | head
static=()
if [[ -n ${GLIBC_STATIC_LIB:-} ]]; then static=(-L"$GLIBC_STATIC_LIB"); fi
time gcc "${static[@]}" -static -O2 -pthread "$entry"/prover/*.s -o "$build/prover" -lm
if readelf -l "$build/prover" | grep 'INTERP'; then
    echo "expected statically linked prover" >&2
    exit 1
fi
stat -c 'linked prover %s bytes' "$build/prover"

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
if [[ ${LINK_PREBUILT:-0} != 1 ]]; then
    FINAL_ASM=accelerated bash "$t/build-final.sh" "$build/asm-accelerated" "$matrix"
fi
case ${TERMINAL_COLUMNS:-11}/${TERMINAL_DRAWS:-} in
    11/) wire=fast11-compact ;;
    14/15-12-9|14/15-12-9-graded) wire=fast14-compact-$TERMINAL_DRAWS ;;
    *) echo "Unsupported terminal layout" >&2; exit 2 ;;
esac
tail -n1 "$build/asm-accelerated/final.s" | grep -Fx "# unified-wire=$wire"
python3 -B "$t/assemble_final.py" "$stage/submissions/final/prover" \
    "$handoff" "$build" "$entry/prover" --step "$step"
python3 -B "$t/cpu_floor.py" "$entry/prover" "${UNIFIED_CPU:-v4}"
ps -eo pid,etime,rss,comm --sort=-rss | head
static=()
if [[ -n ${GLIBC_STATIC_LIB:-} ]]; then static=(-L"$GLIBC_STATIC_LIB"); fi
time gcc "${static[@]}" -static -O2 -pthread "$entry"/prover/*.s -o "$build/prover" -lm
if readelf -l "$build/prover" | grep 'INTERP'; then
    echo "expected statically linked prover" >&2
    exit 1
fi
stat -c 'linked prover %s bytes' "$build/prover"

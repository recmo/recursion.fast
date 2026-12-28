#!/usr/bin/env bash
# Package the unchanged recursive tiers, witness sender and unified terminal
# driver. Usage: package-native.sh BUILD MATRIX ENTRY [HANDOFF.S] [STEP]
set -euo pipefail
u=submissions/final/packed674/unified
t=$u/terminal
build=$(realpath -m "${1:?build directory}")
matrix=$(realpath "${2:?compact terminal matrix}")
entry=$(realpath -m "${3:?entry directory}")
step=${5:-15}
if [[ ${TERMINAL_DRAWS:-} == 15-12-9-private-1600 ]]; then
    export TERMINAL_HORIZON=${TERMINAL_HORIZON:-26}
fi
mkdir -p "$build"
if [[ ${REUSE_RECURSIVE:-0} == 1 ]]; then
    [[ $step == 15 && ${UNIFIED_CPU:-v4} == v4 && -z ${4:-} ]] || {
        echo "Reusing checked-in tiers requires step 15, v4 and the existing handoff" >&2
        exit 2
    }
elif [[ -n ${4:-} ]]; then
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
    14/15-12-9|14/15-12-9-graded|14/15-12-9-shared|14/15-12-9-bits|14/15-12-9-private-1841|14/15-12-9-private-1600) wire=fast14-compact-$TERMINAL_DRAWS ;;
    *) echo "Unsupported terminal layout" >&2; exit 2 ;;
esac
tail -n1 "$build/asm-accelerated/final.s" | grep -Fx "# unified-wire=$wire"
# Older assemblies use the original 48-window policy without a marker.
horizon=$(tail -n6 "$build/asm-accelerated/final.s" | sed -n 's/^# terminal-horizon=//p')
if [[ ${horizon:-48} != "${TERMINAL_HORIZON:-48}" ]]; then
    echo "Terminal search horizon mismatch (built ${horizon:-48}, requested ${TERMINAL_HORIZON:-48})" >&2
    exit 2
fi
if [[ ${REUSE_RECURSIVE:-0} == 1 ]]; then
    mkdir -p "$entry"
    mkdir "$entry/prover"
    cp submissions/final/prover/{dispatch,handoff,prover-v2,prover-v4,qblob,qblob_leaf}.s "$entry/prover/"
    tail -n4 "$build/asm-accelerated/final.s" | grep -Fx '# terminal-cpu=v4'
    cp "$build/asm-accelerated/final.s" "$entry/prover/unified-accelerated.s"
else
    stage=$(realpath "${PACKED674_STAGE:-.lake/674work/native-agent/release}")
    python3 -B "$t/assemble_final.py" "$stage/submissions/final/prover" \
        "$handoff" "$build" "$entry/prover" --step "$step"
    python3 -B "$t/cpu_floor.py" "$entry/prover" "${UNIFIED_CPU:-v4}"
fi
ps -eo pid,etime,rss,comm --sort=-rss | head
cc=${GCC:-gcc}
static=()
if [[ -n ${GLIBC_STATIC_LIB:-} ]]; then cc=gcc; static=(-L"$GLIBC_STATIC_LIB"); fi
time "$cc" "${static[@]}" -static -O2 -pthread "$entry"/prover/*.s -o "$build/prover" -lm
if readelf -l "$build/prover" | grep 'INTERP'; then
    echo "expected statically linked prover" >&2
    exit 1
fi
stat -c 'linked prover %s bytes' "$build/prover"

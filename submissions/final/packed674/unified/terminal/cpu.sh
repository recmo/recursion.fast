# Match the accelerated terminal build. Use AVX2 when the full Zen 4 tier is unavailable.
flags=" $(awk -F ': ' '/^flags/{print $2; exit}' /proc/cpuinfo) "
for feature in avx2 bmi1 bmi2 f16c fma movbe pclmulqdq; do
    if [[ $flags != *" $feature "* ]]; then
        echo "Timing requires x86-64-v3 with PCLMULQDQ. Missing $feature" >&2
        exit 1
    fi
done
tier=v4
for feature in avx512f avx512bw avx512cd avx512dq avx512vl avx512vbmi vpclmulqdq gfni; do
    if [[ $flags != *" $feature "* ]]; then tier=v3; fi
done
case ${UNIFIED_CPU:-$tier} in
    v3) tier=v3; features=+pclmulqdq ;;
    v4) [[ $tier == v4 ]] || { echo "AVX-512 tier unavailable" >&2; exit 1; }
        features=+pclmulqdq,+vpclmulqdq,+gfni,+avx512vbmi ;;
    *) echo "Choose UNIFIED_CPU=v3 or v4" >&2; exit 2 ;;
esac
export RUSTFLAGS="-C target-cpu=x86-64-$tier -C target-feature=$features -C opt-level=3"
export TERMINAL_RUSTFLAGS="$RUSTFLAGS"
echo "Terminal build uses $RUSTFLAGS"

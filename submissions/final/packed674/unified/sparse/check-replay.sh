#!/usr/bin/env bash
# Development test of V.runSeq on an unsigned native fixture. No verifier
# or certificate file is written to the submission or to the badge tree.
set -euo pipefail
src=$(realpath "$(dirname "$0")")
tree=$(realpath "${1:?Lake development tree}")
overlay=$(realpath "${2:?matching development oleans}")
badge=$(realpath "${3:?matching development badge build directory}")
out=$(realpath -m "${4:?fresh build directory}")
fixture=$(realpath "${5:?unsigned fixture directory}")
stream=$(realpath "${6:?signed intermediate stream directory}")
mkdir "$out"
ps -eo pid,etime,rss,comm --sort=-rss | head
(
    cd "$tree"
    LEAN_PATH="$overlay:$(lake env printenv LEAN_PATH)" lean -j1 -s131072 -R "$src" \
        -c "$out/CheckReplay.c" "$src/CheckReplay.lean"
)
cd "$out"
# Link the test main with the submission emitted by the development gate.
# Only the four conflicting entry-point symbols are local in this copy.
objcopy --localize-symbol=main --localize-symbol=run_main --localize-symbol=_lean_main \
    --localize-symbol=l_main___boxed "$badge/RFBadgeVerify.o" library.o
# Clean rf-cert modules use the rfentry package prefix. The gate emits
# the same unprefixed submission symbol for both build trees.
leanc -O2 -Dinitialize_Solution=initialize_RFBadgeVerify \
    -Dinitialize_rfentry_Solution=initialize_RFBadgeVerify \
    -Dlp_rfentry_RecursionFast_Challenge_submission=l_RecursionFast_Challenge_submission \
    -c CheckReplay.c -o diagnostic.o
rsp="$badge/.lake/build/bin/verify.rsp"
head -1 "$rsp" | grep -q 'RFBadgeLink.c.o.export'
test "$(grep -c '/RFBadgeVerify.o"$' "$rsp")" = 1
sed -e '1d' -e '/\/RFBadgeVerify.o"$/,$d' "$rsp" > imports.rsp
leanc -o replay diagnostic.o library.o @imports.rsp
LEAN_NUM_THREADS=1 ./replay "$fixture" "$stream"

#!/usr/bin/env bash
# Check the unary proof format and authenticated openings against native output.
set -euo pipefail
u=$(realpath submissions/final/packed674/unified)
tree=$(realpath "${1:?baseline certificate run}/work/tree")
fixture=$(realpath "${2:?terminal fixture directory}")
out=$(realpath -m "${3:?isolated output directory}")
mkdir -p "$out"
cd "$tree"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
# Build the archived reader with the unary offsets. This directory is isolated
# from the baseline certificate and never overwrites the baseline oleans.
sed 's/21752/21736/g;s/6224/6208/g' submission/PackedBundle0301.lean > "$out/PackedBundle0301.lean"
ps -eo pid,etime,rss,comm --sort=-rss | head
lean -j1 -s131072 -R "$out" -o "$out/PackedBundle0301.olean" "$out/PackedBundle0301.lean"
lean -j1 -s131072 -R "$u" -o "$out/UnifiedCodec.olean" "$u/UnifiedCodec.lean"
lean -j1 -s131072 --run "$u/CheckCodec.lean" "$fixture"

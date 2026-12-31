#!/usr/bin/env bash
# Local experiment using the organiser's Gate and a previously built private
# tree. Reuse the link inputs only when the organiser import list is identical.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
org=$(realpath "${1:?organiser checkout}")
tree=$(realpath "${2:?accelerated private certificate tree}")
loader=$(realpath "${3:?loader for the organiser binaries}")
out=$(realpath -m "${4:?new scratch directory}")
mkdir "$out"
cd "$out"
export LEAN_PATH="$out:$tree/.lake/build/lib/lean:$org/.lake/build/lib/lean:$(find "$org/.lake/packages" -path '*/.lake/build/lib/lean' -type d | paste -sd:):$(lean --print-prefix)/lib/lean"
python3 "$src/parity_stage.py" "$out"
cp "$src/Parity76.lean" "$src/ParityLanes76.lean" .
for name in Parity76 ParityLanes76 LoweredProjection; do
    ps -eo pid,etime,rss,comm --sort=-rss | head || true
    lean -j1 -s524288 -o "$name.olean" "$name.lean"
done
mkdir badge
ps -eo pid,etime,rss,comm --sort=-rss | head || true
"$loader" "$org/harness/lean-tools/.lake/build/bin/gate" Solution RecursionFast.Challenge.certified \
    --manifest "$org/.lake/rf/manifest.sha256" --allowed-imports "$org/.lake/rf/allowlist.txt" \
    --badge RecursionFast.Challenge.submission "$out/badge" >gate.log 2>&1
grep '^gate: PASS' gate.log
cmp badge/RFBadgeLink.lean "$tree/badge/RFBadgeLink.lean"
sed -e "s|/results/work/tree/badge/RFBadgeVerify.o|$out/badge/RFBadgeVerify.o|g" \
    -e "s|/results/work/tree/badge|$tree/badge|g" "$tree/badge/.lake/build/bin/verify.rsp" > local.rsp
grep -Fq "$out/badge/RFBadgeVerify.o" local.rsp
ps -eo pid,etime,rss,comm --sort=-rss | head || true
leanc -c -O3 -DNDEBUG -o badge/RFBadgeVerify.o badge/RFBadgeVerify.c
"$(lean --print-prefix)/bin/clang" @local.rsp -o badge/verify

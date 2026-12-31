#!/usr/bin/env bash
# Local experiment using the organiser's Gate and a previously built private
# tree. Reuse organiser objects only for a subset of the staged imports.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
org=$(realpath "${1:?organiser checkout}")
tree=$(realpath "${2:?accelerated private certificate tree}")
loader=$(realpath "${3:?loader for the organiser binaries}")
out=$(realpath -m "${4:?new scratch directory}")
overlay=$(realpath "${5:?compiled reader overlay}")
template=$(realpath "${6:?path to template.bin}")
mkdir "$out"
cd "$out"
export LEAN_PATH="$out:$tree/.lake/build/lib/lean:$org/.lake/build/lib/lean:$(find "$org/.lake/packages" -path '*/.lake/build/lib/lean' -type d | paste -sd:):$(lean --print-prefix)/lib/lean"
export LEAN_PATH="$out:$overlay:$LEAN_PATH"
python3 -B "$src/freeze76.py" "$template" Frozen76.lean
cat >ProbeReader76.lean <<'LEAN'
import Frozen76
import PrivateSubmission
namespace Trial.Entry.Public
open RecursionFast
-- A diagnostic for the acceptance predicate only. No extractor claim.
def probe : Submission :=
  { Packed674.Columns14.PrivateEntry.submission with V := fixedV }
theorem completeProbe (vk : Digest) :
    CompleteWithError (Rel (probe.acc vk)) (probe.P vk) (probe.V vk) 0 :=
  fallback_ok fixedPlan probe rfl rfl rfl vk
end Trial.Entry.Public
LEAN
for name in Frozen76 ProbeReader76; do
    ps -eo pid,etime,rss,comm --sort=-rss | head || true
    lean -j1 -s524288 -o "$name.olean" "$name.lean"
done
mkdir badge
# Compile the acceptance predicate against its completeness theorem only.
# No certification of the extractor or knowledge error is implied here.
ps -eo pid,etime,rss,comm --sort=-rss | head || true
"$loader" "$org/harness/lean-tools/.lake/build/bin/gate" ProbeReader76 Trial.Entry.Public.completeProbe \
    --manifest "$org/.lake/rf/manifest.sha256" --allowed-imports "$org/.lake/rf/allowlist.txt" \
    --badge Trial.Entry.Public.probe "$out/badge" >gate.log 2>&1
grep '^gate: PASS' gate.log
comm -23 <(sort -u badge/RFBadgeLink.lean) <(sort -u "$tree/badge/RFBadgeLink.lean") > missing
if test -s missing; then cat missing >&2; exit 1; fi
sed -e "s|/results/work/tree/badge/RFBadgeVerify.o|$out/badge/RFBadgeVerify.o|g" \
    -e "s|/results/work/tree/badge|$tree/badge|g" "$tree/badge/.lake/build/bin/verify.rsp" > local.rsp
grep -Fq "$out/badge/RFBadgeVerify.o" local.rsp
ps -eo pid,etime,rss,comm --sort=-rss | head || true
leanc -c -O3 -DNDEBUG -o badge/RFBadgeVerify.o badge/RFBadgeVerify.c
"$(lean --print-prefix)/bin/clang" @local.rsp -o badge/verify

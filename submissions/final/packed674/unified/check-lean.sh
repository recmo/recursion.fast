#!/usr/bin/env bash
# Targeted Lean checks against the existing certified joint dependency tree.
# This does not replace rf-cert on the assembled submission.
set -euo pipefail
p=$(realpath submissions/final/packed674)
tree=$(realpath "${1:?path to the baseline certificate run}/work/tree")
out=$(realpath -m "${2:-.lake/674work/unified/lean}")
mkdir -p "$out"
cd "$tree"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
check_module() {
    ps -eo pid,etime,rss,comm --sort=-rss | head
    echo "Checking $2"
    lean -j1 -s131072 -R "$p/$1" -o "$out/$2.olean" "$p/$1/$2.lean"
}
check_module joint Joint
for module in Bridge Ladder Schedule Resources Candidates Commit Opening Selector Batch Phases Program Reduction Recovery Witness Transcript Projection Fast Refinement; do
    check_module unified "Unified$module"
done

#!/usr/bin/env bash
# Targeted Lean checks against the existing certified joint dependency tree.
# This does not replace rf-cert on the assembled submission.
set -euo pipefail
p=$(realpath submissions/final/packed674)
tree=$(realpath "${1:?path to the baseline certificate run}/work/tree")
out=$(realpath -m "${2:-.lake/674work/unified/lean}")
mkdir -p "$out"
if [[ -n ${3:-} ]]; then stream=$(realpath "$3"); fi
cd "$tree"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
check_module() {
    ps -eo pid,etime,rss,comm --sort=-rss | head
    echo "Checking $2"
    lean -j1 -s131072 -R "$p/$1" -o "$out/$2.olean" "$p/$1/$2.lean"
}
check_module joint Joint
for module in JointInner JointWitness JointDispatch JointFront JointChain JointXRead JointXLift JointXCost JointXTape JointXSelector JointXBudget; do check_module joint "$module"; done
for module in Bridge Ladder Schedule Resources Candidates Commit Opening Selector Batch Phases Program Reduction Descent Recovery Witness Transcript Projection Fast Refinement Dispatch Machine Expand Budget Guard Combined Select Emit NodeOut Binding EmitBudget Direct; do
    check_module unified "Unified$module"
done
python3 -B "$p/unified/reader.py" "$tree/submission/Lvm6Inner4XFront.lean" > "$out/UnifiedReader.lean"
python3 -B "$p/unified/front.py" "$tree/submission" > "$out/UnifiedFront.lean"
for module in UnifiedReader UnifiedFront; do
    ps -eo pid,etime,rss,comm --sort=-rss | head
    echo "Checking $module"
    lean -j1 -s131072 -R "$out" -o "$out/$module.olean" "$out/$module.lean"
done
check_module unified UnifiedAlignment
check_module unified UnifiedSegment
python3 -B "$p/unified/levels.py" "$tree/submission/Lvm6Inner4XDesc.lean" > "$out/UnifiedLevels.lean"
ps -eo pid,etime,rss,comm --sort=-rss | head
lean -j1 -s131072 -R "$out" -o "$out/UnifiedLevels.olean" "$out/UnifiedLevels.lean"
check_module unified UnifiedDecode
check_module unified UnifiedSelectFrame
python3 -B "$p/unified/projections.py" "$tree/submission/Lvm6Inner4XDesc.lean" > "$out/UnifiedProjections.lean"
ps -eo pid,etime,rss,comm --sort=-rss | head
lean -j1 -s131072 -R "$out" -o "$out/UnifiedProjections.olean" "$out/UnifiedProjections.lean"
check_module unified UnifiedOutput
check_module unified UnifiedDecoderSound
check_module unified UnifiedEntry
lean -j1 -s131072 --run "$p/unified/CheckWalk.lean"
if [[ -n ${3:-} ]]; then
    lean -j1 -s524288 --run "$p/unified/CheckCheckpoint.lean" "$stream"
else
    lean -j1 -s131072 "$p/unified/CheckCheckpoint.lean"
fi
lean -j1 -s131072 --run "$p/unified/MeasureMachine.lean"
lean -j1 -s131072 --run "$p/unified/MeasureCircuit.lean"

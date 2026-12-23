#!/usr/bin/env bash
# Targeted Lean checks against the existing certified joint dependency tree.
# This does not replace rf-cert on the assembled submission.
set -euo pipefail
p=$(realpath submissions/final/packed674)
tree=$(realpath "${1:?path to the baseline certificate run}/work/tree")
out=$(realpath -m "${2:-.lake/674work/unified/lean}")
mkdir -p "$out"
bash "$p/unified/check-terminal.sh" "$1" "$out"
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
check_generated() {
    local module=$1 generator=$2 input=$3
    python3 -B "$p/unified/$generator.py" "$tree/submission$input" > "$out/$module.lean"
    ps -eo pid,etime,rss,comm --sort=-rss | head
    echo "Checking $module"
    lean -j1 -s131072 -R "$out" -o "$out/$module.olean" "$out/$module.lean"
}
check_generated UnifiedReader reader /Lvm6Inner4XFront.lean
check_generated UnifiedFront front ""
check_module unified UnifiedAlignment
check_module unified UnifiedSegment
check_generated UnifiedLevels levels /Lvm6Inner4XDesc.lean
check_module unified UnifiedDecode
check_module unified UnifiedSelectFrame
check_generated UnifiedProjections projections /Lvm6Inner4XDesc.lean
check_module unified UnifiedOutput
check_module unified UnifiedDecoderSound
check_module unified UnifiedEntry
check_generated UnifiedForest forest /Lvm6Inner4Whir4Ext.lean
check_module unified UnifiedSeed
check_generated UnifiedSimulation simulation /Lvm6Inner4Whir4Ext.lean
check_module unified UnifiedLogSound
check_module unified UnifiedSeparation
check_module unified UnifiedCharge
check_module unified UnifiedTerminalLaw
check_module unified UnifiedSecurity
check_module joint JointXSelectSem
check_module joint JointXBranch
check_module joint JointXDecode
check_module unified UnifiedLegacy
check_module unified UnifiedFallback
check_module unified UnifiedCertificate
check_module joint JointXTerminal
check_module unified UnifiedUnpack
check_module unified UnifiedFinish
check_module unified UnifiedFinishSem
check_module unified UnifiedPacket
check_module unified UnifiedOuter
check_module unified TerminalHeader
lean -j1 -s131072 --run "$p/unified/CheckWalk.lean"
if [[ -n ${3:-} ]]; then
    lean -j1 -s524288 --run "$p/unified/CheckCheckpoint.lean" "$stream"
else
    lean -j1 -s131072 "$p/unified/CheckCheckpoint.lean"
fi
lean -j1 -s131072 "$p/unified/CheckSigned.lean"
lean -j1 -s131072 --run "$p/unified/MeasureMachine.lean"
check_module unified TerminalCore
check_module unified TerminalTyped
check_module unified TerminalLinks
check_module unified TerminalTrace
check_module unified TerminalStatements
check_module unified TerminalGuard
check_module unified TerminalSigned
check_module unified TerminalMatrix
check_module unified TerminalPlacement
check_module unified TerminalStorage
check_module unified TerminalView
check_module unified UnifiedInstance
check_module unified TerminalCells
check_module unified UnifiedSponge
check_module unified UnifiedSignature
check_module unified UnifiedDigest
check_module unified UnifiedEndpoints
check_module unified UnifiedReads
check_module unified UnifiedTranspose
check_module unified UnifiedPhysical
check_module unified UnifiedTypedRead
check_module unified UnifiedTypedWeight
check_module unified UnifiedPlanes
check_module unified UnifiedFrob
check_module unified UnifiedClaimBridge
check_module unified TerminalPacket
check_module unified TerminalParse
for module in UnifiedWire UnifiedTypedPhase UnifiedGrid UnifiedGridSpec UnifiedWireFast UnifiedScalarFast UnifiedWeightFast UnifiedFrontFast TerminalReplay TerminalEvents TerminalAcceptance TerminalWire TerminalInputs TerminalReduce TerminalSlices TerminalPhases TerminalBatch TerminalFold TerminalOpening TerminalSuffix TerminalTail TerminalNodeWeight TerminalTreeWeight TerminalSelect TerminalWeight TerminalSound UnifiedCodec UnifiedPadOpt UnifiedPlaneOpt UnifiedScalarOpt UnifiedLanes UnifiedBlocks UnifiedCoefficient UnifiedContraction UnifiedInputOpt UnifiedOptimized UnifiedDot UnifiedDotState UnifiedDotInput UnifiedDotPlane UnifiedDotFast UnifiedDotCache UnifiedDotScalar UnifiedDotRuns UnifiedDotBank UnifiedDotGather UnifiedDotPrepared UnifiedLive UnifiedDotCapture UnifiedDotLookup UnifiedDotDirect; do
    check_module unified "$module"
done
lean -j1 -s131072 "$p/unified/CheckCodec.lean"
lean -j1 -s131072 "$p/unified/DomainPrefix.lean"
lean -j1 -s131072 "$p/unified/CheckEquation.lean"
lean -j1 -s131072 --run "$p/unified/TerminalMeasure.lean"
lean -j1 -s131072 --run "$p/unified/MeasureCircuit.lean"

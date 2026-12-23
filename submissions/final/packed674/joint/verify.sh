#!/usr/bin/env bash
# Run from the repository root in the Nix dev shell. The packed rf-cert
# tree is read-only. Each run gets a fresh module directory.
#   bash submissions/final/packed674/joint/verify.sh RUN OUTPUT
#   bash .../verify.sh RUN OUTPUT --wiring JointWiring Fully.Qualified.theoremName
set -euo pipefail
j=submissions/final/packed674/joint
if [[ $# != 2 && ( $# != 5 || ${3:-} != --wiring ) ]]; then
    echo "usage: $0 RUN OUTPUT [--wiring MODULE THEOREM]" >&2
    exit 2
fi
tree=$(realpath "$1/work/tree")
base=$tree/submission
test -f "$tree/.lake/build/lib/lean/PackedBundle0363.olean"
test -f "$tree/challenge/Challenge.lean"
mkdir -p "$2"
out=$(mktemp -d "$(realpath "$2")/joint-XXXXXXXX")
echo "joint development build $out"
export LEAN_PATH="$out:$(cd "$tree" && lake env printenv LEAN_PATH)"
printf '%s\n' "$LEAN_PATH" > "$out/lean-path"
python3 -B "$j/emitter.py" "$base/Lvm6Inner4Out.lean" > "$out/Lvm6Inner4Out.lean"
python3 -B "$j/circuit/components.py" "$base/Lvm6Inner4Node.lean" > "$out/JointCircuitComponents.lean"
modules=(
    Lvm6Inner4Out Unary Fast Joint JointInner JointWitness JointPrivate
    JointDispatch JointFront JointChain JointResources JointLayout JointCapacity
    JointStack JointSecurity JointCheck JointEntry
    JointEmit JointNodeOut JointFinish JointParse
    JointCircuit JointCircuitSig JointCircuitView JointCircuitComponents JointCircuitTrace
    JointXRead JointXLift JointXTape JointXCost JointXSelector JointXSelectSem
    JointXBudget JointXMachine JointXBranch JointXDecode JointXSecurity JointXCertificate
    JointXBaseline JointXTerminal JointXRecover JointXReady
)
for mod in "${modules[@]}"; do
    case "$mod" in
        Lvm6Inner4Out|JointCircuitComponents) ;;
        Unary|Fast) cp "$j/../unary/$mod.lean" "$out/" ;;
        *) cp "$j/$mod.lean" "$out/" ;;
    esac
done
if [[ $# == 5 ]]; then
    python3 -B "$j/solution.py" "$tree/challenge/Challenge.lean" "$out" "$4" "$5" > "$out/extension.order"
    mapfile -t extension < "$out/extension.order"
    modules+=("${extension[@]}" Solution)
fi

compile_joint_module() {
    local mod=$1
    printf 'Checking %s\n' "$mod"
    (
        flock 9 || exit 1
        ps -eo pid,etime,rss,comm --sort=-rss | head
        lean -j1 -s131072 -R "$out" -o "$out/$mod.olean" "$out/$mod.lean"
    ) 9>/tmp/rf674-native.lock > "$out/$mod.log" 2>&1 || {
        cat "$out/$mod.log" >&2
        return 1
    }
    printf '%s\n' "$mod" >> "$out/checked"
    # Release the memory lock between independent compiler invocations.
    sleep 0.1
}
for mod in "${modules[@]}"; do
    compile_joint_module "$mod"
done
if [[ $# == 5 ]]; then
    echo "Compiled supplied wiring theorem and Solution.lean. Run rf-cert on the assembled entry separately."
else
    echo "Development checks passed. Joint terminal wiring was not supplied. No Solution.lean was generated."
fi

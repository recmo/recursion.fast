#!/usr/bin/env bash
# Run in the Nix shell with the 14-column submission dependencies on LEAN_PATH.
set -euo pipefail
: "${LEAN_PATH:?set LEAN_PATH to the packaged Lean dependencies}"
src=$(cd "$(dirname "$0")" && pwd)
out=$(realpath -m "${1:?fresh output directory}")
mkdir "$out"
export LEAN_PATH="$out:$LEAN_PATH"
lean_cmd=(lean)
if [[ -n ${RS_LEAN_BIN:-} ]]; then
    lean_cmd=("$RS_LEAN_BIN")
    if [[ -n ${RS_LOADER:-} ]]; then lean_cmd=("$RS_LOADER" "$RS_LEAN_BIN"); fi
fi
ps -eo pid,etime,rss,comm --sort=-rss | head || true
rustc --edition 2024 --test "$src/shared_codec.rs" -o "$out/codec"
SHARED_FIXTURE="$out" "$out/codec"
shift
cd "$out"
for m in BitLabels BitWire Shared{Layout,Compact,Shift,Spec,Block,Wire,Instances,Gate,Matrix,Joined,Grid,Twin,GateTwin,MatrixTwin,GridTwin,Reader,Prefix,Fixture}; do
    cp "$src/$m.lean" .
    "${lean_cmd[@]}" -j1 -s65536 "$m.lean" -o "$m.olean"
done
python3 -B "$src/shared_chain.py" SharedChain.lean
"${lean_cmd[@]}" -j1 -s131072 SharedChain.lean -o SharedChain.olean
cp "$src/CheckShared.lean" .
"${lean_cmd[@]}" -j1 -s65536 --run CheckShared.lean .
cat >Audit.lean <<'LEAN'
import SharedGridTwin
import BitWire
#print axioms Packed674.Shared.gridSpec
#print axioms Packed674.Shared.capture_twin
#print axioms Packed674.Shared.compact_shift
#print axioms BitLabels.wire_iff
LEAN
"${lean_cmd[@]}" -j1 Audit.lean
if (( $# )); then
    for m in CheckSharedPrefix CheckSharedReader; do
        cp "$src/$m.lean" .
        "${lean_cmd[@]}" -j1 -s131072 --run "$m.lean" "$@"
    done
fi

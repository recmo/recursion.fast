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
reader=CheckSharedReader
variant=()
if [[ ${1:-} == --bits ]]; then
    shift
    cp "$src/BitPaths.lean" .
    python3 -B "$src/bit_reader.py" BitReader.lean
    for m in BitPaths BitReader; do
        "${lean_cmd[@]}" -j1 -s131072 "$m.lean" -o "$m.olean"
    done
    reader=CheckBits
    variant=(--bits)
    sed -e '1a import BitReader' -e 's/SharedReader.verify/BitReader.verify/g' \
        "$src/CheckSharedReader.lean" >CheckBits.lean
else
    cp "$src/CheckSharedReader.lean" .
fi
python3 -B "$src/shared_accept.py" SharedAcceptance.lean "${variant[@]}"
"${lean_cmd[@]}" -j1 -s131072 SharedAcceptance.lean -o SharedAcceptance.olean
PYTHONPATH="$src${PYTHONPATH:+:$PYTHONPATH}" python3 -B -c \
    'from pathlib import Path; import joint_cert; joint_cert.adaptive(Path("templates"))'
python3 -B "$src/shared_history.py" templates SharedHistory.lean
python3 -B "$src/shared_replay.py" templates SharedReplay.lean "${variant[@]}"
if (( ! ${#variant[@]} )); then
    python3 -B "$src/shared_draw.py" templates .
    for m in Shared{Late,Domain,Scan,Mask,Law,Plans}; do
        "${lean_cmd[@]}" -j1 -s131072 "$m.lean" -o "$m.olean"
    done
fi
for m in SharedHistory SharedReplay; do
    "${lean_cmd[@]}" -j1 -s131072 "$m.lean" -o "$m.olean"
done
if (( ! ${#variant[@]} )); then
    python3 -B "$src/shared_pipeline.py" templates .
    cp "$src/SharedHeader.lean" .
    python3 -B "$src/shared_entry.py" templates .
    python3 -B "$src/shared_policy.py" templates .
    python3 -B "$src/shared_trail.py" templates .
    cp "$src/SharedTests.lean" .
    python3 -B "$src/shared_events.py" templates .
    python3 -B "$src/shared_rows.py" templates .
    for m in Shared{Pipeline,Path,Layer,Carry,Run,Header,Unified,Submission,Finish} \
             Shared{Hidden,Pulls,Seed,Fold,Routes,Policy,Exceptions,Trail,FrontData} \
             Shared{Tests,Events,Quota,Post,Later,Switch,GridProof,Roots,Posted,Bytes} \
             Shared{Visible,Freeze,Hits,Bind,Coverage,Certified}; do
        "${lean_cmd[@]}" -j1 -s131072 "$m.lean" -o "$m.olean"
    done
fi
if (( $# )); then
    cp "$src/CheckSharedDispatch.lean" .
    cp "$src/CheckSharedPrefix.lean" .
    for m in CheckSharedPrefix CheckSharedDispatch "$reader"; do
        "${lean_cmd[@]}" -j1 -s131072 --run "$m.lean" "$@"
    done
fi

#!/usr/bin/env bash
# Run from the repository root with the organizer's Lean dependencies built.
set -euo pipefail
here=$(dirname "$(realpath "$0")")
src=submissions/final/lean
out=$(realpath "${1:?directory from run.sh}")
test -s "$out/l0-176.bin"
test -s "$out/l0-192.bin"
# Import just the executable Merkle definitions and their bounds from the
# submission. This lets the replay run without building the entire entry.
mkdir -p "$out/lean"
{
    echo 'import RecursionFast.Contract.Security'
    echo 'namespace Lvm.Bip'
    echo 'open RecursionFast'
    sed -n '/^abbrev Bytes : Type := List UInt8$/p' "$src/PackedBundle0059.lean"
    sed -n '/^def keptMchg /,/^  Vector.ofFn fun i : Fin 32 => if keptMchg/p;
        /^def u32LE /,/^$/p; /^def hdr5Bytes /p' "$src/BipartiteMerkle.lean"
    echo 'end Lvm.Bip'
    sed -n '/^section ScopePackedTree$/,/^end ScopePackedTree$/p' "$src/PackedBundle0301.lean"
} > "$out/lean/tree.in"
if [[ -z "${LEAN_PATH:-}" ]]; then
    LEAN_PATH=$(lake env printenv LEAN_PATH)
fi
export LEAN_PATH="$out/lean:$LEAN_PATH"
ps -eo pid,etime,rss,comm --sort=-rss | head -10 || true
lean -j1 -R "$here" -o "$out/lean/CompactL0.olean" "$here/CompactL0.lean"
for n in 176 192; do
    # The 192-byte fixture models the earlier column placement.
    sed "s/first => 176/first => $n/" "$out/lean/tree.in" > "$out/lean/PackedBundle0301.lean"
    lean -j1 -R "$out/lean" -o "$out/lean/PackedBundle0301.olean" "$out/lean/PackedBundle0301.lean"
    lean -j1 -R "$here" -o "$out/lean/LeafQuery.olean" "$here/LeafQuery.lean"
    lean -j1 --run "$here/Replay.lean" "$n" "$out/l0-$n.bin"
done

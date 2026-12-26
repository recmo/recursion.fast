#!/usr/bin/env bash
# Run from a Nix development shell with the final Lean submission built.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$src/../../.." && pwd)
base=${RS_BASE:-$repo/.lake/lean-audit/out}
if [[ ! -f "$base/SparsePack021.olean" || ! -f "$base/PackedBundle0307.olean" ]]; then
    echo "Set RS_BASE to the compiled final submission library directory." >&2
    exit 1
fi
mkdir -p "$repo/.lake"
out=$(mktemp -d "$repo/.lake/placement14.XXXXXXXX")
echo "Build directory $out"
export LEAN_PATH="$out:$(realpath "$base"):$(cd "${RS_LAKE_ROOT:-$repo}" && lake env printenv LEAN_PATH)"
cd "$src"
for mod in SparsePages ColumnTiles ColumnPlacement ColumnMLE ColumnClaim ColumnPacking \
           ColumnPages ColumnMask ColumnPoint ColumnPackedMLE; do
    echo "Checking $mod"
    ps -eo pid,etime,rss,comm --sort=-rss | head || true
    dir=$src
    if [[ $mod == SparsePages ]]; then dir="$src/../lean"; fi
    (cd "$dir" && lean -j1 -o "$out/$mod.olean" "$mod.lean") | tee "$out/$mod.log"
done
if grep -E 'sorryAx|declaration uses .sorry.' "$out"/*.log; then
    exit 1
fi

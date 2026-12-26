#!/usr/bin/env bash
# Run in the Nix development shell with a built final submission.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$src/../../.." && pwd)
base=${RS_BASE:-$repo/.lake/lean-audit/out}
if [[ ! -f "$base/PackedBundle0312.olean" ]]; then
    echo "Set RS_BASE to the compiled final submission library directory." >&2
    exit 1
fi
mkdir -p "$repo/.lake"
out=$(mktemp -d "$repo/.lake/columns14.XXXXXXXX")
echo "Build directory $out"
export LEAN_PATH="$out:$(realpath "$base"):$(cd "${RS_LAKE_ROOT:-$repo}" && lake env printenv LEAN_PATH)"
cd "$src"
python3 -B column_check.py
python3 -B column_grid.py > "$out/ColumnsGrid.lean"
for mod in PackedMixture RS130Guess RS130Occupancy RS130Dual PackedBundle0320 \
           ColumnSelection ColumnFactor ColumnWitness ColumnCharges ColumnsGrid ColumnBound; do
    case "$mod" in
        ColumnsGrid) dir="$out" ;;
        Column*) dir="$src" ;;
        *) dir="$src/../lean" ;;
    esac
    echo "Checking $mod"
    ps -eo pid,etime,rss,comm --sort=-rss | head || true
    (cd "$dir" && lean -j1 -o "$out/$mod.olean" "$mod.lean")
done

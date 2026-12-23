#!/usr/bin/env bash
# Rebuild the affected baseline bundles with the updated scheduler.
# All outputs are separate from the existing certificate tree.
set -euo pipefail
p=$(realpath submissions/final/packed674)
tree=$(realpath "${1:?baseline certificate run}/work/tree")
out=$(realpath -m "${2:?output directory}")
mkdir -p "$out"
cd "$tree"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
python3 - <<'PYTHON' > "$out/affected.txt"
from pathlib import Path
import re
seen = {}
def rebuild(name):
    if name not in seen:
        path = Path("submission", name + ".lean")
        seen[name] = False
        if path.exists():
            deps = re.findall(r"^import (\w+)", path.read_text(), re.M)
            if name == "PackedBundle0346" or any([rebuild(d) for d in deps]):
                print(name)
                seen[name] = True
    return seen[name]
assert rebuild("PackedBundle0362")
PYTHON
while read -r module; do
    src="submission/$module.lean"
    if [[ $module == PackedBundle0346 ]]; then
        awk -v file="$p/PackedDispatch.lean" '
          /^section ScopePackedDispatch$/ {
            print
            while ((getline line < file) > 0) if (line !~ /^import /) print line
            replacing=1
            next
          }
          /^end ScopePackedDispatch$/ { replacing=0; found=1 }
          !replacing {print}
          END {if (!found || replacing) exit 1}' "$src" > "$out/$module.lean"
        src="$out/$module.lean"
    fi
    ps -eo pid,etime,rss,comm --sort=-rss | head
    echo "Checking $module"
    lean -j1 -s131072 -R "$(dirname "$src")" -o "$out/$module.olean" "$src"
done < "$out/affected.txt"

#!/usr/bin/env bash
# Build the #946-derived release outside the development submission tree.
set -euo pipefail
p=submissions/final/packed674
w=.lake/674work
export PACKED674_STAGE="${PACKED674_STAGE:-$w/native-agent/release}"
if [[ ${1:-} != --assembled-prover ]]; then
    bash "$p/integrated/build.sh"
fi
base="$PACKED674_STAGE/submissions/final"
mkdir -p "$w"/{profile120,fast120,submissions/final}
cp "$base/claim.json" "$w/submissions/final/"
cp "$base/lean/"*.lean "$w/fast120/"
cp "$base/lean/"{CombinedBudget,Lvm6Inner4Whir4Ext}.lean "$w/profile120/"
python3 - "$w/fast120/Lvm6Params17BS.lean" <<'PY'
from pathlib import Path
import sys
path = Path(sys.argv[1])
text = path.read_text()
old = 'def logCapBits : ℕ := 96'
assert text.count(old) == 1
path.write_text(text.replace(old, 'def logCapBits : ℕ := 120'))
PY
sha256sum --check "$p/reuse.sha256"
python3 "$p/reuse.py"
python3 "$p/ladder.py"
cp "$w/reuse/"{CombinedBudget,Lvm6Inner4Whir4Ext}.lean "$w/fast120/"
python3 "$p/stage.py" --release --prover "$PACKED674_STAGE/prover" | tee "$w/last-release.log"
stage=$(awk 'NR == 1 && $1 == "stage" {print $2}' "$w/last-release.log")
test -n "$stage"
python3 "$p/package.py" "$stage"

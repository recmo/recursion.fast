#!/usr/bin/env bash
# First run build.sh. The checkout needs the normal Lean dependencies built.
set -euo pipefail
p=submissions/final/packed674
stage=.lake/674work
test -f "$stage/submissions/final/lean/Solution.lean"
if [[ -z "${LEAN_PATH:-}" ]]; then
    export LEAN_PATH="$(lake env printenv LEAN_PATH)"
fi
python3 "$p/profile674.py" > "$stage/Profile.lean"
python3 "$p/bands.py" > "$stage/Bands.lean"
for f in "$p"/{Sampler,Parameters}.lean "$stage"/{Profile,Bands}.lean; do
    ps -eo pid,etime,rss,comm --sort=-rss | head || true
    echo "checking $f"
    lean -j2 "$f"
done

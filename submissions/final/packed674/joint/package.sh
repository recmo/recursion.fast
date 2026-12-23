#!/usr/bin/env bash
# Stage a full 16-step entry in a fresh directory, preserving the original checkout.
set -euo pipefail
j=submissions/final/packed674/joint
run=${1:?packed rf-cert run directory}
out=${2:?fresh output directory}
: "${PACKED674_STAGE:?prepared packed674 workspace}"
mkdir "$out"
python3 -B "$j/release.py" "$run" "$out/unbundled"
python3 -B "$j/bundle.py" "$out/unbundled" "$out/submissions/final"
python3 -B "$j/../integrated/prepare.py" "$PACKED674_STAGE/src"
bash "$j/native/terminal.sh" "$out/native" 16
cp -r "$out/native/prover" "$out/submissions/final/"
PYTHONPATH="$j" python3 -B - "$out/submissions/final" <<'PY'
from pathlib import Path
from release import check_sizes
import sys
entry = Path(sys.argv[1])
check_sizes(entry/'lean',entry/'claim.json',entry)
PY
(
    cd "$out"
    find submissions/final -type f -print0 | LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS
    tar --sort=name --owner=0 --group=0 --numeric-owner --mtime=@0 -cf - submissions/final | gzip -n > joint.tar.gz
    sha256sum joint.tar.gz
)

#!/usr/bin/env bash
# Package the private control only. Never copy this certificate into a public build.
set -euo pipefail
src=$(dirname "$(realpath "$0")")
root=$(realpath "$src/../../../..")
cert=$(realpath "${1:?private certificate run with work/tree/submission}")
native=$(realpath "${2:?native76 output for the original private 26-window release}")
dest=$(realpath -m "${3:?empty build root}")
overlay=${4:-}
mkdir "$dest"
git -C "$root" archive HEAD harness scripts lean-toolchain | tar -C "$dest" -x
cd "$dest"
entry=submissions/final
mkdir -p "$entry/lean"
python3 -B - "$cert" "$native" <<'PY'
from pathlib import Path
import json, sys
cert, native = map(Path, sys.argv[1:])
report = json.loads((cert/'certificate.json').read_text())
if report['status'] != 'ok':
    raise ValueError('unchecked source tree')
if b'WHIR-P76' in (native/'linked').read_bytes():
    raise ValueError('specialized prover requires its own certificate')
PY
cp "$cert"/work/tree/submission/*.lean "$entry/lean/"
if [[ -n $overlay ]]; then
    for module in SpeedMatrix SparsePhi SpeedLanes4 LoweredProjection; do
        cmp "$overlay/$module.lean" "$src/../internal/$module.lean"
        cp "$overlay/$module.lean" "$entry/lean/"
    done
fi
cp -r "$native/prover" "$entry/"
cat >"$entry/claim.json" <<'JSON'
{
  "error": "1/340282366920938463463374607431768211456",
  "completeness_error": "0",
  "qV": 16384,
  "fuel_base": 281474976710656,
  "fuel_per_word": 8192
}
JSON
ps -eo pid,etime,rss,comm --sort=-rss | head || true
rf-cert final --quick
cmp logs/cert/run.*/Challenge.lean "$cert/work/Challenge.lean"
cmp logs/cert/run.*/bin/prover "$native/linked"
find "$entry" -type f -print0 | LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS
tar --sort=name --owner=0 --group=0 --numeric-owner --mtime=@0 -cf - "$entry" | gzip -n > final.tar.gz
sha256sum final.tar.gz

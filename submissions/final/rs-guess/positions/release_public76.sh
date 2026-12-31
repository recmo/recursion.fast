#!/usr/bin/env bash
# Stage a fresh 14/11/9 entry, then check the source rules, claim and link.
set -euo pipefail
src=$(dirname "$(realpath "$0")")
root=$(realpath "$src/../../../..")
base=$(realpath "${1:?staged private tree/submission}")
radius=$(realpath "${2:?refitted radius directory}")
static=$(realpath "${3:?DynamicMatrix76StaticData.lean from certify76.sh}")
native=$(realpath "${4:?native76 output from a joined 14/11/9 build}")
lz4=$(realpath "${5:?liblz4.so}")
dest=$(realpath -m "${6:?new scratch checkout}")
mkdir "$dest"
git -C "$root" archive HEAD harness scripts lean-toolchain | tar -C "$dest" -x
cd "$dest"
entry=submissions/final
mkdir submissions
grep -aqF 'WHIR-P76-R14' "$native/linked"
python3 -B "$src/pack_lean76.py" --base "$base" --radius "$radius" --static "$static" \
    --lz4 "$lz4" --output "$entry"
cp -r "$native/prover" "$entry/"
ps -eo pid,etime,rss,comm --sort=-rss | head || true
rf-cert final --quick
cmp logs/cert/run.*/bin/prover "$native/linked"
find "$entry" -type f -print0 | LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS
tar --sort=name --owner=0 --group=0 --numeric-owner --mtime=@0 -cf - "$entry" | gzip -n > final.tar.gz
sha256sum final.tar.gz

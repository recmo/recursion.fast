#!/usr/bin/env bash
# Verify existing files with the Rust reader built alongside the assembled driver.
set -euo pipefail
driver=$(realpath "$1")
out=$(realpath "$2")
fixtures=$(realpath "$3")
templates=$(realpath "${5:-$fixtures}")
q=$4
case $q in
    14) other=15 ;;
    15) other=14 ;;
    *) exit 2 ;;
esac
test -x "$out/linked"
export RF_SETUP="$out/setup"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
ps -eo pid,etime,rss,comm --sort=-rss | head || true
rustc --edition 2024 -C target-cpu=x86-64-v3 -C target-feature=+pclmulqdq -O \
    --test "$driver/src/embedded.rs" -o roundtrip
FIXTURES="$templates" ./roundtrip
reader=$out/target/release/unified_final
fixture16="$fixtures/stream/timed16"
if [[ -d "$fixtures/stream/timed16-public$q" ]]; then fixture16="$fixtures/stream/timed16-public$q"; fi
cp "$fixture16/vk.hex" .
tail -c32 "$fixtures/stream/statements" | od -An -tx1 -v | tr -d ' \n' > statement
packet() {
    local file="$fixtures/stream/trial$1.bin"
    if [[ -f "$fixtures/stream/timed16-public$1/proof.bin" ]]; then
        file="$fixtures/stream/timed16-public$1/proof.bin"
    fi
    cp "$file" proof.bin
}
packet "$q"
length=$(od -An -tu8 -N8 proof.bin)
calls=$(od -An -tu8 -j "$((8+length))" -N8 proof.bin | tr -d ' ')
CHECK_SPEED=1 "$reader" verify | grep -F "accepted $calls queries"
reject() {
    if "$reader" verify "$@" >negative.log 2>&1; then
        echo "accepted invalid input" >&2
        exit 1
    fi
    grep -Fx reject negative.log
}
reject 200
reject "$((length-59))"
reject "$((length-1))"
packet "$other"
reject
# Exercise the assembly handoff without giving it a valid signed checkpoint.
ulimit -c 0
python3 -B - "$out/linked" "$fixture16" <<'PY'
from pathlib import Path
import subprocess, sys
with open("stderr","wb") as err, subprocess.Popen(
        [sys.argv[1],"step",str(Path.cwd())], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
        stderr=err) as proc:
    assert proc.stdout.readline() == b"ready\n"
    for name in ("prev.stmt","leaf.bin"):
        Path(name).write_bytes((Path(sys.argv[2])/name).read_bytes())
    Path("prev.bin").write_bytes(bytes(613952))
    proc.communicate(b"go\n", timeout=30)
    assert proc.returncode != 0
PY
grep -F 'step requires a signed checkpoint' stderr

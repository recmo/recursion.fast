#!/usr/bin/env bash
# Local benchmark only. Supply a v3 terminal built by build-final.sh.
set -euo pipefail
here=$(dirname "$(realpath "$0")")
prover=$(realpath "$here/../../../../../prover")
terminal=$(realpath "${1:?v3 terminal assembly}")
out=$(realpath -m "${2:?fresh local build directory}")
grep -qx '# terminal-cpu=v3' "$terminal"
mkdir "$out"
ps -eo pid,etime,rss,comm --sort=-rss | head -10 || true
python3 -B "$here/local_avx2.py" "$out/intermediate.s" "${@:3}"
# Use the release CPU gate generator with the original dispatcher, before
# the v4-only floor was installed. Check that the release is its v4 form.
python3 -B - "$here" "$prover" "$out" <<'PY'
from pathlib import Path
import runpy
import sys
here, prover, out = map(Path, sys.argv[1:])
guard = runpy.run_path(str(here.parents[1] / "cpu_floor.py"))["guard"]
release = (prover / "dispatch.s").read_text()
s = release.replace("0x00982203", "0x00982201")
s = s.replace("\ttestl $4, %r15d\n\tjz .Lunsupported_terminal\n", "")
s = s.replace(".Lunsupported_terminal:\n", "\t# below x86-64-v2:\n")
if guard(s, "v4") != release:
    raise ValueError("unexpected dispatch")
(out / "dispatch.s").write_text(guard(s, "v3"))
PY
static=${GLIBC_STATIC_LIB:-$(dirname "$(echo /nix/store/*-glibc-*-static/lib/libc.a)")}
gcc -L"$static" -static -O2 -pthread "$out/dispatch.s" \
    "$prover"/{handoff,prover-v4,qblob,qblob_leaf}.s \
    "$out/intermediate.s" "$terminal" -o "$out/prover" -lm

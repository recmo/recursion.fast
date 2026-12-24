#!/usr/bin/env bash
# Development only. This leaves the production assembly unchanged. The separate
# v2 executable selects a B proof at step 3 and must never be submitted.
set -euo pipefail
p=submissions/final/packed674/integrated
stage=${PACKED674_STAGE:-.lake/674work/integrated}
src=$stage/prover
tmp=$stage/short
mkdir -p "$tmp"
python3 - "$src/prover-v2.s" "$tmp/v2.s" <<'PY'
from pathlib import Path
import sys
a,b=map(Path,sys.argv[1:])
s=a.read_text()
# Previous signed file's trailer index, then the parsed child's signature index.
for operand in ('-4776(%rcx,%rax)','112(%rbx)'):
    pat='cmpq\t$28, '+operand
    assert s.count(pat)==1
    s=s.replace(pat,'cmpq\t$2, '+operand)
b.write_text(s)
PY
ps -eo pid,etime,rss,comm --sort=-rss | head
static=()
if [[ -n "${GLIBC_STATIC_LIB:-}" ]]; then static=(-L"$GLIBC_STATIC_LIB"); fi
gcc "${static[@]}" -static -pthread -O2 "$src"/{dispatch,pack,portable,prover-v4,prover-v4p,qblob,qblob_leaf}.s \
    "$tmp/v2.s" -o "$tmp/three" -lm
ps -eo pid,etime,rss,comm --sort=-rss | head
python3 "$p/replay.py" "$tmp/three" "$@" --steps 3 --require-packed --cpu v2

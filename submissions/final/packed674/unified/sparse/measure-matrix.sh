#!/usr/bin/env bash
# Offline, single-core microbenchmark. Keep all generated files out of the badge tree.
set -euo pipefail
src=$(realpath "$(dirname "$0")")
badge=$(realpath "${1:?certified work/tree/badge}")
trace=$(realpath "${2:?previously accepted sparse terminal.trace}")
out=$(realpath -m "${3:?fresh output directory}")
cpu=${4:?available CPU number}
ps -eo pid,etime,rss,comm --sort=-rss | head
mkdir "$out"
cd "$out"
export LEAN_NUM_THREADS=1
taskset -pc "$cpu" "$$"
sha256sum "$badge/RFBadgeVerify.o" "$trace"
# Retain the exported Lean functions and initialization code in a local
# copy. Resolve the same imports as check-replay.sh, without a badge main.
objcopy --localize-symbol=main --localize-symbol=run_main --localize-symbol=_lean_main \
    --localize-symbol=l_main___boxed "$badge/RFBadgeVerify.o" library.o
rsp="$badge/.lake/build/bin/verify.rsp"
head -1 "$rsp" | grep -q 'RFBadgeLink.c.o.export'
test "$(grep -c '/RFBadgeVerify.o"$' "$rsp")" = 1
sed -e '1d' -e '/\/RFBadgeVerify.o"$/,$d' "$rsp" > imports.rsp
cc -O2 -I"$(lean --print-prefix)/include" -c "$src/measure-matrix.c" -o main.o
leanc -o measure main.o library.o @imports.rsp
./measure "$trace" | tee samples.txt
python3 - <<'PY'
from statistics import median
with open('samples.txt') as f:
    rows = [line.split() for line in f if line.startswith('direct_ns ')]
assert len(rows) == 31
for col, label in [(2, "Wall"), (3, "Thread CPU")]:
    ns = [int(row[col]) for row in rows]
    print(f'{label} first {ns[0]:,} ns. Next 30 median {median(ns[1:]):,} ns, min {min(ns[1:]):,}, max {max(ns[1:]):,}.')
PY

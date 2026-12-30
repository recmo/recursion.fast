#!/usr/bin/env bash
# Standalone timing executable. Link master definitions read-only from
# the staged Lean object. No harness or submission file is modified.
set -euo pipefail
out=$(realpath "${1:?existing benchmark scratch directory}")
src=$(cd "$(dirname "$0")" && pwd)
badge=$(realpath "${LEAN_STAGE:?certificate work/tree}/badge")
export JOINT_DIR="$out"
ps -eo pid,etime,rss,comm --sort=-rss | head || true
cd "$out"
python3 -B "$src/native_replay.py" > Reader.lean
lean -j1 -s524288 -c Reader.c Reader.lean
# The staged certificate object was compiled in the anonymous package.
sed -i 's/lp_rfentry_/l_/g' Reader.c
# Leave the badge's entry points alone and give the test its own names.
leanc -O2 -Dmain=__wrap_main -D_lean_main=reader_start -Dl_main___boxed=reader_box \
    -Drun_main=reader_run -Dinitialize_rfentry_UnifiedFast=initialize_RFBadgeVerify \
    -c Reader.c -o Reader.o
grep -q RFBadgeLink.c.o.export <(head -1 "$badge/.lake/build/bin/verify.rsp")
sed -e '1d' -e "s|/results/work/tree/badge|$badge|g" "$badge/.lake/build/bin/verify.rsp" > local.rsp
"$(lean --print-prefix)/bin/clang" -Wl,--wrap=main Reader.o @local.rsp -o reader
./reader

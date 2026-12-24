#!/usr/bin/env bash
# Development kernel microprofile of the submitted theorem's dependency closure.
set -euo pipefail
p=$PWD/submissions/final/packed674
stage=$(realpath "${1:?pass the directory that holds entry/ and olean/}")
shift
test -s "$stage/olean/Solution.olean"
test -s "$stage/organiser-path"
export LEAN_PATH="$stage/olean:$(cat "$stage/organiser-path")"
export RF_SOURCE="$stage/entry/lean"
export RF_TRACE_STARTS=1
export LEAN_STACK_SIZE_KB=131072 LEAN_NUM_THREADS=1
unset RF_MODULE RF_INCLUDE_BASE
ps -eo pid,etime,rss,comm --sort=-rss | head || true
log="$stage/candidate.timing"
time lean -j1 -s131072 --run "$p/Profile674.lean" "$@" >"$log"
if grep '^error ' "$log"; then exit 1; fi
grep '^checked ' "$log"
awk '$1=="total"{s+=$2}END{print s " ms summed module time"}' "$log"
{ echo module,milliseconds; awk '$1=="total"{print $3 "," $2}' "$log" | sort -t, -k2nr; } >"$stage/modules.csv"
grep -E '^(total|decl) ' "$log" | sort -rnk2 | sed -n '1,20p'

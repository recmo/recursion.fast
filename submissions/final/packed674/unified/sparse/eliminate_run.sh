#!/usr/bin/env bash
# Offline native comparison and alternating compiled Lean matrix benchmark.
set -euo pipefail
sp=$(realpath "$(dirname "$0")")
out=$(realpath -m "${1:?new output directory}")
src=$(realpath "${2:?compact42 terminal directory}")
packet=$(realpath "${3:?signed intermediate}")
driver=$(realpath "${4:?development driver with library.o and imports.rsp}")
cpu=${5:-0}
ps -eo pid,etime,rss,comm --sort=-rss | head
mkdir "$out"
export CARGO_TARGET_DIR="$out/target" LEAN_NUM_THREADS=1
python3 -B "$sp/eliminate.py" "$src/matrix.bin" "$out/data"
python3 -B "$sp/eliminate_place.py" "$out/data" "$out/placed"
rustc --edition 2024 -O "$sp/eliminate_equiv.rs" -o "$out/equiv"
"$out/equiv" "$out/data/reference.bin" "$out/data"
"$out/equiv" "$out/data/reference.bin" "$out/placed"
python3 -B "$sp/eliminate_stage.py" "$src" "$out/dense"
python3 -B "$sp/eliminate_stage.py" "$src" "$out/aligned" --aligned
echo "mod compact_wire;" > "$out/dense/wire_test.rs"
rustc --edition 2024 --test "$out/dense/wire_test.rs" -o "$out/wire-test"
"$out/wire-test"
for variant in base dense aligned; do
    case "$variant" in
      base) export TERMINAL_SRC="$src";;
      dense) export TERMINAL_SRC="$out/dense" REDUCED_MATRIX="$out/data";;
      aligned) export TERMINAL_SRC="$out/aligned" REDUCED_MATRIX="$out/placed";;
    esac
    bash "$sp/run.sh" "$out/run-$variant" "$src/matrix.bin" "$packet" 2>&1 | tee "$out/$variant.log"
done
rustc --edition 2024 -C opt-level=3 -C panic=abort -C target-feature=+pclmulqdq \
    -L dependency="$out/target/release/deps" --extern primitives="$(echo "$out"/target/release/deps/libexperimental_primitives*.rlib)" \
    "$sp/eliminate_check.rs" -o "$out/check"
cc -O2 -I"$(lean --print-prefix)/include" -c "$sp/measure-matrix.c" -o "$out/main.o"
leanc -o "$out/paired" "$out/main.o" "$driver/library.o" @"$driver/imports.rsp"
files=("$out/data/reference.bin" "$out/data/entries.bin" "$out/placed/logical.bin" "$out/placed/entries.bin")
for name in base dense; do
    trace="$out/run-$name/terminal.trace"
    log="$out/$name.times"
    taskset -c "$cpu" "$out/paired" "$trace" "${files[@]}" > "$log"
    for idx in 0 1 2 3; do
        answer=$("$out/check" "$trace" "${files[$idx]}")
        grep -Fx "variant$((idx+1)) $answer" "$log"
    done
    python3 - "$log" <<'PY'
import sys, statistics
rows = [line.split() for line in open(sys.argv[1])]
assert rows[0][2:] == rows[1][2:]
for i,name in enumerate(('live','rebuilt','dense','original indices','aligned')):
    times = [r for r in rows if r[0]==f'variant{i}' and r[1]=='direct_ns']
    assert len(times)==31
    print(name, 'elapsed and CPU medians, ms', *(statistics.median(int(r[c]) for r in times[1:])/1e6 for c in (3,4)))
PY
done

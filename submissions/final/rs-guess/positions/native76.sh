#!/usr/bin/env bash
# Build just the AVX2 native half. The Lean certificate is checked separately.
set -euo pipefail
src=$(dirname "$(realpath "$0")")
root=$(realpath "$src/../../../..")
driver=$(realpath "${1:?staged driver}")
prefix=$(realpath "${2:?AVX2 prefix directory}")
tools=$(realpath "${3:?pinned assembly tools}")
out=$(realpath -m "${4:?fresh output directory}")
mkdir "$out"
cd "$out"
mkdir prover
cp "$root/submissions/final/prover/"{handoff,qblob,qblob_leaf}.s prover/
grep -q 'callq.*unified_step_lvm_unifiedaccelerated' "$prefix/intermediate.s"
cp "$prefix/intermediate.s" prover/intermediate.s
# The adapter inherits the v2 symbol name. Only its AVX2 implementation is linked.
python3 -B - "$prefix/dispatch.s" <<'PY'
from pathlib import Path
import sys
s = Path(sys.argv[1]).read_text()
assert 'testl $16, %r15d\n\tjz .Lunsupported_terminal' in s
assert 'andl\t$0x00982203' in s
Path('prover/dispatch.s').write_text(
    '# AVX2 prefix and terminal with PCLMULQDQ.\n' +
    s[s.index('\t.text'):s.index('\t# x86-64-v4: leaf 7')] +
    '.Lfeat_done:\n\ttestl $16, %r15d\n\tjnz .Lgo_v2\n' +
    s[s.index('.Lunsupported_terminal:'):s.index('.Lgo_v4:')] +
    s[s.index('.Lgo_v2:'):s.index('\t.weak')] +
    '\t.section .rodata\n.Lnocpu:\n\t.ascii "Requires AVX2, x86-64-v3 and PCLMULQDQ\\n"\n.Lnocpu_end:\n\t.section .note.GNU-stack,"",@progbits\n')
PY
export CARGO_TARGET_DIR="$out/target" CARGO_PROFILE_RELEASE_LTO=fat
export RUSTFLAGS="-C target-cpu=x86-64-v3 -C target-feature=+pclmulqdq -C opt-level=3"
ps -eo pid,etime,rss,comm --sort=-rss | head || true
cargo rustc --offline --locked --manifest-path "$driver/Cargo.toml" --release -j1 -- \
    --emit=asm -C linker-plugin-lto=no
python3 -B "$tools/asm-compat.py" target/release/deps/unified_final-*.s final.tmp
python3 -B "$tools/suffix-asm.py" unifiedaccelerated final.tmp prover/terminal.s
grep -q '^unified_step_lvm_unifiedaccelerated:' prover/terminal.s
"${GCC:?use the development shell rf-gcc}" -save-temps=obj -static -O2 -pthread prover/*.s -o linked -lm
mkdir setup
RF_SETUP="$out/setup" ./linked setup "$out/setup"
sha256sum linked prover/*.s setup/lvm6-q*.bin > SHA256SUMS

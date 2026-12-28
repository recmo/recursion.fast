#!/usr/bin/env bash
# Build the development step-16 prover from the same signed-checkpoint input
# as the intermediate driver. Only the outer signed file is written to /work.
set -euo pipefail
u=submissions/final/packed674/unified
stage=$(realpath "${PACKED674_STAGE:-.lake/674work/native-agent/release}")
out=$(realpath -m "${1:?driver build directory}")
matrix=$(realpath "${2:?compact terminal matrix}")
columns=${TERMINAL_COLUMNS:-11}
wire=fast$columns-compact
if [[ ${TERMINAL_DRAWS:-} == 15-12-9-private-1600 ]]; then
    : "${TERMINAL_HORIZON:=26}"
fi
if [[ ${TERMINAL_HORIZON:-48} != 48 ]] &&
   [[ ! ${TERMINAL_DRAWS:-} =~ ^15-12-9-private-(1841|1600)$ || ! $TERMINAL_HORIZON =~ ^([0-9]|[1-3][0-9]|4[0-7])$ ]]; then
    echo "TERMINAL_HORIZON must be 0..48 and requires a private terminal" >&2
    exit 2
fi
if [[ -n ${TERMINAL_DRAWS:-} ]]; then
    if [[ $columns != 14 || ! $TERMINAL_DRAWS =~ ^15-12-9(-graded|-shared|-bits|-private-(1841|1600))?$ ]]; then
        echo "TERMINAL_DRAWS=15-12-9 requires TERMINAL_COLUMNS=14" >&2
        exit 2
    fi
    wire=$wire-$TERMINAL_DRAWS
fi
case $columns in
    11) ;;
    14)
        mkdir -p "$out"
        PACKED674_STAGE="$stage" bash submissions/final/rs-guess/stage_pin.sh "$out"
        stage="$out/pin"
        export PACKED674_STAGE="$stage"
        ;;
    *) echo "Choose 11 or 14 columns" >&2; exit 2 ;;
esac
bash "$u/witness/stage.sh" "$out" joint
sed -i 's/^name = "unified_joint"/name = "unified_final"/' "$out/Cargo.toml"
cp "$stage/src/crates/r3core/examples/packed674/service.rs" "$out/src/"
python3 -B "$u/terminal/stage_fast11.py" "$stage/src/crates" "$out/src/terminal" "$matrix"
if [[ $columns == 14 ]]; then
    python3 -B submissions/final/rs-guess/stage_opening.py --terminal "$out/src/terminal"
fi
if [[ ${TERMINAL_DRAWS:-} =~ ^15-12-9-(bits|private-(1841|1600))$ ]]; then
    python3 -B submissions/final/rs-guess/bit_trial.py --bank 1841 --stage "$out/src/terminal"
elif [[ -n ${TERMINAL_DRAWS:-} ]]; then
    policy=(--target 38388)
    if [[ $TERMINAL_DRAWS == 15-12-9-graded || $TERMINAL_DRAWS == 15-12-9-shared ]]; then
        policy=(--graded --target 38007)
    fi
    python3 -B submissions/final/rs-guess/stopping.py --recover "${policy[@]}" \
        --stage "$out/src/terminal"
fi
if [[ ${TERMINAL_DRAWS:-} =~ ^15-12-9-(shared|bits|private-(1841|1600))$ ]]; then
    python3 -B submissions/final/rs-guess/stage_shared.py "$out/src/terminal"
fi
cp "$matrix" "$out/src/terminal/matrix.bin"
{
    echo '#![allow(dead_code)]'
    echo 'mod terminal;'
    sed -n '/^mod checkpoint;/,/^    assert_eq!(&j.pi\[72\.\.104\]/p' "$u/driver.rs"
    cat <<'RUST'
    let (pi,tr) = terminal::prove(oracle::get(), &j, vk, node_stmt(&a,&b),
        include_bytes!("terminal/matrix.bin"));
    let queries:Vec<_> = tr.iter().map(|(q,_)|q.as_slice()).collect();
    let (answers,sig) = signer.sign(&queries);
    assert!(answers.iter().eq(tr.iter().map(|(_,a)| a)));
    assert_eq!(signer.signs.load(std::sync::atomic::Ordering::Relaxed), 2);
    assert!(format::sig_ok(&vk, &format::trace_digest(&tr), &sig));
    let bytes = format::to_file(&format::Signed{pi,tr,sig});
    std::fs::write("proof.bin", bytes).unwrap();
    println!("done");
    std::io::stdout().flush().unwrap();
}
RUST
} > "$out/src/main.rs"
python3 -B "$u/terminal/intermediate_speed.py" "$out/src"
if [[ ${TERMINAL_DRAWS:-} == 15-12-9-private-* ]]; then
    # Keep a copy of the exact bit-packed input for incremental comparisons.
    mkdir "$out/bit-reference"
    mv "$out/src" "$out/bit-reference/src"
    python3 -B submissions/final/rs-guess/internal/stage.py "$out/bit-reference" "$out" \
        --split "${TERMINAL_DRAWS##*-}" --horizon "${TERMINAL_HORIZON:-48}"
fi
if [[ ${3:-} == --stage-only ]]; then
    exit 0
fi
ps -eo pid,etime,rss,comm --sort=-rss | head
if [[ -n ${FINAL_ASM:-} ]]; then
    [[ $FINAL_ASM == accelerated ]]
    python3 -B "$u/terminal/stage_hook.py" "$out/src/main.rs"
    printf 'lto = "fat"\ncodegen-units = 1\n' >> "$out/Cargo.toml"
    case ${UNIFIED_CPU:-v4} in
        v3) flags="-C target-cpu=x86-64-v3 -C target-feature=+pclmulqdq -C opt-level=3" ;;
        v4) flags="-C target-cpu=x86-64-v4 -C target-feature=+pclmulqdq,+vpclmulqdq,+gfni,+avx512vbmi -C opt-level=3" ;;
        *) exit 2 ;;
    esac
    RUSTFLAGS="$flags" cargo rustc --offline --manifest-path "$out/Cargo.toml" --release -j1 -- \
        --emit=asm -C linker-plugin-lto=no
    python3 -B "$stage/src/tools/asm-compat.py" "$out"/target/release/deps/unified_final-*.s "$out/final.tmp"
    python3 -B "$stage/src/tools/suffix-asm.py" "unified$FINAL_ASM" "$out/final.tmp" "$out/final.s"
    if [[ ${TERMINAL_HORIZON:-48} != 48 ]]; then
        printf '\n# terminal-horizon=%s\n' "$TERMINAL_HORIZON" >> "$out/final.s"
    fi
    printf '\n# terminal-cpu=%s\n\n# unified-wire=%s\n' "${UNIFIED_CPU:-v4}" "$wire" >> "$out/final.s"
    exit
fi
static=()
if [[ -n ${GLIBC_STATIC_LIB:-} ]]; then static=(-L "native=$GLIBC_STATIC_LIB"); fi
RUSTFLAGS="${FINAL_FLAGS:--C target-cpu=x86-64-v2 -C target-feature=+pclmulqdq,+crt-static -C opt-level=2}" \
    cargo rustc --offline --manifest-path "$out/Cargo.toml" --release -j1 -- "${static[@]}"

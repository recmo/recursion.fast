#!/usr/bin/env bash
# Build the development step-16 prover from the same signed-checkpoint input
# as the intermediate driver. Only the outer signed file is written to /work.
set -euo pipefail
u=submissions/final/packed674/unified
stage=$(realpath "${PACKED674_STAGE:-.lake/674work/native-agent/release}")
out=$(realpath -m "${1:?driver build directory}")
matrix=$(realpath "${2:?compact terminal matrix}")
bash "$u/witness/stage.sh" "$out" joint
sed -i 's/^name = "unified_joint"/name = "unified_final"/' "$out/Cargo.toml"
cp "$stage/src/crates/r3core/examples/packed674/service.rs" "$out/src/"
case ${UNIFIED_WIRE:-dense} in
    dense) python3 -B "$u/terminal/stage_open.py" "$stage/src/crates" "$out/src/terminal" ;;
    sparse|nine|eleven|eleven132|eleven130|fast11|fast12|fast17|fast18)
        search=${UNIFIED_SEARCH:-window}
        if [[ $search == adaptive ]]; then
            [[ $UNIFIED_WIRE != sparse ]] || { echo "adaptive search requires nine or eleven" >&2; exit 2; }
            search=first
        fi
        UNIFIED_SEARCH="$search" python3 -B "$u/sparse/stage.py" --terminal-only "$stage/src/crates" "$out/src/terminal"
        if [[ $UNIFIED_WIRE != sparse ]]; then
            python3 -B "$u/sparse/nine.py" native "$out/src/terminal"
            profile=()
            if [[ $UNIFIED_WIRE == fast12 || $UNIFIED_WIRE == fast17 || $UNIFIED_WIRE == fast18 ]]; then
                [[ $search == first ]] && [[ $UNIFIED_SEARCH == first ]] || exit 2
                schedule=fast_schedule
                if [[ $UNIFIED_WIRE == fast12 ]]; then schedule=fallback12; fi
                python3 -B "$u/sparse/$schedule.py" native "$out/src/terminal"
                if [[ $UNIFIED_WIRE == fast18 ]]; then
                    python3 -B "$u/sparse/fast_schedule18.py" native "$out/src/terminal"
                fi
                python3 -B "$u/terminal/fast_first.py" "$out/src/terminal"
            fi
            if [[ $UNIFIED_WIRE == eleven || $UNIFIED_WIRE == eleven132 || $UNIFIED_WIRE == eleven130 || $UNIFIED_WIRE == fast11 ]]; then
                python3 -B "$u/sparse/eleven_wire.py" native "$out/src/terminal"
                python3 -B "$u/sparse/eleven_domain.py" native "$out/src/terminal"
                profile=(--eleven)
                if [[ $UNIFIED_WIRE == eleven132 ]]; then
                    python3 -B "$u/sparse/tight_l0.py" native "$out/src/terminal"
                    profile=(--tight)
                elif [[ $UNIFIED_WIRE == eleven130 || $UNIFIED_WIRE == fast11 ]]; then
                    python3 -B "$u/sparse/tight_l0.py" native "$out/src/terminal" --width
                    if [[ $UNIFIED_WIRE == fast11 ]]; then
                        [[ ${UNIFIED_SEARCH:-} == first ]] || exit 2
                        python3 -B "$u/sparse/revive.py" native "$out/src/terminal"
                        python3 -B "$u/terminal/fast_first.py" "$out/src/terminal"
                    fi
                    profile=(--width)
                fi
            fi
            if [[ ${UNIFIED_SEARCH:-window} == adaptive ]]; then
                python3 -B "$u/sparse/adaptive_stage.py" "$out/src/terminal" "${UNIFIED_CHUNKS:?shared search budget required}" "${profile[@]}"
            fi
        fi
        ;;
    *) echo "unknown UNIFIED_WIRE" >&2; exit 2 ;;
esac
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
if [[ ${UNIFIED_WIRE:-} == fast11 && ${UNIFIED_PIPELINE:-1} == 1 ]]; then
    for pass in intermediate_speed front_speed crt_speed; do
        python3 -B "$u/terminal/$pass.py" "$out/src"
    done
    sed -i '/let j = prove::prove_signed/i\    let started = std::time::Instant::now();
        /let j = prove::prove_signed/a\    eprintln!("Intermediate signed in {:?}", started.elapsed());' "$out/src/main.rs"
    sed -i '/let bound = bind(\&mut tr, commit/i\    let phase = Instant::now();
        /let bound = bind(\&mut tr, commit/a\    eprintln!("Initial commitment and seed {:?}", phase.elapsed()); let phase = Instant::now();
        /let claims = sponge_gkr::prove/a\    eprintln!("Sponge reduction {:?}", phase.elapsed()); let phase = Instant::now();
        /let sizes = open(tr, bound/i\    eprintln!("Typed reduction and batching {:?}", phase.elapsed());' "$out/src/terminal/mod.rs"
fi
ps -eo pid,etime,rss,comm --sort=-rss | head
if [[ -n ${FINAL_ASM:-} ]]; then
    [[ $FINAL_ASM == portable || $FINAL_ASM == accelerated ]]
    python3 -B "$u/terminal/stage_hook.py" "$out/src/main.rs" "${UNIFIED_WIRE:-dense}"
    printf 'lto = "fat"\ncodegen-units = 1\n' >> "$out/Cargo.toml"
    flags="-C target-cpu=x86-64-v2 -C opt-level=2"
    if [[ $FINAL_ASM == accelerated ]]; then flags+=" -C target-feature=+pclmulqdq"; fi
    if [[ $FINAL_ASM == accelerated && ${UNIFIED_WIRE:-} == fast* ]]; then
        case ${UNIFIED_CPU:-v4} in
            v3) flags="-C target-cpu=x86-64-v3 -C target-feature=+pclmulqdq -C opt-level=3" ;;
            v4) flags="-C target-cpu=x86-64-v4 -C target-feature=+pclmulqdq,+vpclmulqdq,+gfni,+avx512vbmi -C opt-level=3" ;;
            *) exit 2 ;;
        esac
    fi
    RUSTFLAGS="$flags" cargo rustc --offline --manifest-path "$out/Cargo.toml" --release -j1 -- \
        --emit=asm -C linker-plugin-lto=no
    python3 -B "$stage/src/tools/asm-compat.py" "$out"/target/release/deps/unified_final-*.s "$out/final.tmp"
    python3 -B "$stage/src/tools/suffix-asm.py" "unified$FINAL_ASM" "$out/final.tmp" "$out/final.s"
    if [[ $FINAL_ASM == accelerated && ${UNIFIED_WIRE:-} == fast* ]]; then
        printf "\n# terminal-cpu=%s\n" "${UNIFIED_CPU:-v4}" >> "$out/final.s"
    fi
    if [[ ${UNIFIED_SEARCH:-window} == adaptive ]]; then
        printf "\n# adaptive-chunks=%s\n" "$UNIFIED_CHUNKS" >> "$out/final.s"
    fi
    printf "\n# unified-wire=%s\n" "${UNIFIED_WIRE:-dense}" >> "$out/final.s"
    exit
fi
static=()
if [[ -n ${GLIBC_STATIC_LIB:-} ]]; then static=(-L "native=$GLIBC_STATIC_LIB"); fi
RUSTFLAGS="${FINAL_FLAGS:--C target-cpu=x86-64-v2 -C target-feature=+pclmulqdq,+crt-static -C opt-level=2}" \
    cargo rustc --offline --manifest-path "$out/Cargo.toml" --release -j1 -- "${static[@]}"

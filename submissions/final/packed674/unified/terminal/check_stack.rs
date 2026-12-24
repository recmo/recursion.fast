//! Test the physical writer independently of the typed witness generator.
#![allow(dead_code)]
#[cfg(any(feature = "weights", feature = "gkr"))]
mod check_sponge;
mod format;
mod keccak;
mod rows;
#[cfg(any(feature = "weights", feature = "gkr"))]
mod sponge;
#[cfg(feature = "gkr")]
mod sponge_gkr;
mod stack;
use primitives::field::F64;
use stack::*;

fn fixture() -> format::Signed {
    let tr: Vec<_> = include_str!("lengths.txt")
        .lines()
        .enumerate()
        .map(|(i, n)| (vec![i as u8; n.parse().unwrap()], [(i >> 8) as u8; 32]))
        .collect();
    let (vk, sig) = format::toy_sign(21, &format::trace_digest(&tr));
    let mut pi = rows::header(vk, [1; 32], [2; 32], [3; 32], &[0; 720]);
    pi.resize(166408, 0);
    format::Signed { pi, tr, sig }
}

fn main() {
    let packet = std::env::args_os()
        .nth(1)
        .map(|p| format::from_file(&std::fs::read(p).unwrap()).unwrap())
        .unwrap_or_else(fixture);
    let vk = packet.pi[72..104].try_into().unwrap();
    let f = keccak::node_stmt(
        packet.pi[8..40].try_into().unwrap(),
        packet.pi[40..72].try_into().unwrap(),
    );
    assert!(format::sig_ok(
        &vk,
        &format::trace_digest(&packet.tr),
        &packet.sig
    ));
    let mut q = vec![u64::MAX; WORDS];
    let inputs = write(&mut q, &packet, vk, f);
    assert_eq!(inputs.len(), ACTIVE);
    let blocks = rows::messages(&packet, vk, f);
    let mut prev = [0; 25];
    for (r, mut input) in inputs.iter().copied().enumerate() {
        let mut expected = if (1..TRACE).contains(&r) || (2452..2483).contains(&r) {
            prev
        } else {
            [0; 25]
        };
        for l in 0..17 {
            let at = r.min(ROWS - 1) * 136 + l * 8;
            expected[l] ^= u64::from_le_bytes(blocks[at..at + 8].try_into().unwrap());
        }
        assert_eq!(input, expected);
        keccak256::keccak_f(&mut input);
        assert_eq!(state(&q, 5, r), input);
        if r >= ROWS {
            for seg in 0..6 {
                assert_eq!(state(&q, seg, r), state(&q, seg, ROWS - 1));
            }
        }
        prev = input;
    }
    assert!(q[150 * ROWS..STREAM].iter().all(|&x| x == u64::MAX));
    let mut typed = vec![0; WORDS];
    for (y, x) in typed.iter_mut().enumerate() {
        if moved(y).is_some() {
            *x = (y as u64).wrapping_mul(0xda942042e4dd58b5);
        }
        if (32..45).contains(&(y / PAGE)) {
            *x = (((y % PAGE) >> (y / PAGE - 32)) & 1) as u64;
        }
    }
    place(&mut q, &typed);
    let pub_words: Vec<_> = (0..1024).map(|x| x + 77).collect();
    for y in 0..=ONE_Y + 4 {
        let v = view(&q, &pub_words, y);
        match y {
            0..WORDS => assert_eq!(v, typed[y]),
            WORDS..SIG_Y => {
                let at = (y - WORDS) * 8;
                if at < TRACE * 136 {
                    assert_eq!(v.to_le_bytes(), blocks[at..at + 8]);
                } else {
                    assert_eq!(v, 0);
                }
            }
            SIG_Y..PUB_Y => {
                if y - SIG_Y >= 597 {
                    assert_eq!(v, 0);
                }
            }
            PUB_Y..XS_Y => assert_eq!(v, pub_words[y - PUB_Y]),
            XS_Y..MD_Y => {
                let i = (y - XS_Y) % 512;
                if !(60..509).contains(&i) {
                    assert_eq!(v, 0);
                } else if y < YS_Y {
                    let at = (TRACE + i - 60) * 136 + 8 * ((y - XS_Y) / 512);
                    assert_eq!(v.to_le_bytes(), blocks[at..at + 8]);
                } else {
                    assert_eq!(v, state(&q, 5, TRACE + i - 60)[(y - YS_Y) / 512]);
                }
            }
            MD_Y..ONE_Y => assert_eq!(v, state(&q, 5, 2051)[y - MD_Y]),
            ONE_Y => assert_eq!(v, 1),
            _ => assert_eq!(v, 0),
        }
    }
    let sig: Vec<_> = (0..597)
        .flat_map(|i| view(&q, &pub_words, SIG_Y + i).to_le_bytes())
        .collect();
    assert_eq!(format::from_sig_bytes(&sig), packet.sig);
    #[cfg(feature = "weights")]
    check_sponge::check(&inputs, &q, &pub_words);
    #[cfg(feature = "gkr")]
    check_sponge::gkr(&inputs, &q);
    let limbs = embed(&q);
    assert_eq!(limbs.len(), 1 << 21);
    for (&w, pair) in q.iter().zip(limbs.chunks_exact(2)) {
        assert_eq!((F64(pair[0]) + F64(2) * F64(pair[1])).0, w);
    }
    println!(
        "checked {ACTIVE} permutations, {} virtual cells and {} stack limbs",
        ONE_Y + 5,
        limbs.len()
    );
}

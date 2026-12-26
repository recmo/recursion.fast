use super::reader::{Reader, dot};
use super::*;
use std::time::Instant;

// Use the actual placement certificate as the fixture's source of tile addresses.
fn fixture() -> Vec<F128> {
    let source = include_str!("../../../../lean/ColumnTiles.lean");
    let blocks = source
        .split_once("def blocks : List Block := [")
        .unwrap()
        .1
        .split_once(']')
        .unwrap()
        .0;
    let mut f = vec![F128::ZERO; 16 * 24832];
    let mut used = [false; 2048];
    for line in blocks.lines().filter(|l| l.contains('⟨')) {
        let numbers: Vec<usize> = line
            .split(|c: char| !c.is_ascii_digit())
            .filter(|s| !s.is_empty())
            .map(|s| s.parse().unwrap())
            .collect();
        let [bits, src, dst]: [usize; 3] = numbers.try_into().unwrap();
        for offset in 0..1 << bits {
            let from = (src << bits) + offset;
            let to = (dst << bits) + offset;
            assert!(!std::mem::replace(&mut used[from], true));
            let lane = to % 2 + to / 64 % 4 * 2 + to / 1024 * 8;
            let band = to / 2 % 32 + to / 256 % 4 * 32;
            assert!(lane < 14 && (band < 96 || (band == 96 && lane < 8)));
            for j in 0..256 {
                let p = &mut f[16 * (256 * band + j) + lane];
                assert_eq!(*p, F128::ZERO);
                *p = element(256 * from + j);
            }
        }
    }
    assert_eq!(f.iter().filter(|&&v| v != F128::ZERO).count(), 346112);
    f
}

fn element(i: usize) -> F128 {
    let a = (i as u64 + 1).wrapping_mul(0x9e3779b97f4a7c15);
    F128::new(a, a.rotate_left(21))
}

#[test]
fn short_chain() {
    let _domain = verifier::subdomain::enter(true);
    let o = fs6::oracle::Local::keyed(&[7; 32]);
    let mut f = fixture();
    let mut w: Vec<_> = (0..f.len()).map(|i| element(i + 123)).collect();
    let mut claim = dot(&w, &f);
    for (k, log_k, queries) in [(24832, 15, 16), (1552, 11, 11), (97, 7, 9)] {
        let l = Level {
            log_k,
            folds: 4,
            height: 23,
            queries,
            query_t: u64::MAX,
            row_bytes: 256,
            blocks: &[Block {
                active: &[6, 7, 8, 9],
                seed: u64::MAX,
                fold: &[u64::MAX; 4],
            }],
        };
        let mut tr = Transcript::start(&o, b"short-fold").forbid(vec![]);
        let state = tr.state();
        let start = Instant::now();
        let samples = seed_block(&mut tr, &l.blocks[0], 4, &f);
        let mut out = prove_folds_at(&mut tr, &l, k, f.clone(), w.clone(), claim, samples);
        let elapsed = start.elapsed();
        assert_eq!(out.polynomial.len(), k + 4);
        assert_eq!(dot(&out.weight, &out.polynomial), out.claim);
        assert!(out.polynomial[k..].iter().any(|&v| v != F128::ZERO));
        let (body, _) = tr.finish();
        let mut rd = Reader {
            o: &o,
            body: &body,
            state,
            pending: vec![],
        };
        let seed = rd.seed(&l).unwrap();
        let replay = rd.rounds_at(&l, k, w, claim, seed).unwrap();
        assert!(rd.body.is_empty());
        assert_eq!(replay.claim, out.claim);
        assert_eq!(replay.weight, out.weight);
        assert_eq!(replay.challenges, out.challenges);
        for check in &replay.checks {
            assert_eq!(check.target, check.evaluate(&out.polynomial));
        }
        let rows: Vec<_> = (0..queries)
            .map(|p| {
                let x = F64((p as u64).wrapping_mul(0x94d049bb133111eb));
                let xs = basis(F128::new(x.0, 0), k + 4);
                let mut row = [F128::ZERO; 16];
                for (values, &z) in f.chunks_exact(16).zip(&xs) {
                    for (u, &v) in row.iter_mut().zip(values) {
                        *u += z * v;
                    }
                }
                let y = fold_row(x, &row, &replay.challenges).unwrap();
                assert_eq!(y, dot(&xs, &out.polynomial));
                (x, y)
            })
            .collect();
        eprintln!("k={k} seed and folds {elapsed:?}");
        if k == 97 {
            return;
        }
        let hi = out.polynomial.split_off(k);
        f = out.polynomial;
        (w, claim) = switch_claim_at(
            &l,
            k,
            replay.weight,
            replay.claim,
            &replay.checks,
            &hi,
            &rows,
            element(k),
        )
        .unwrap();
        assert_eq!(w.len(), f.len());
        assert_eq!(dot(&w, &f), claim);
    }
}

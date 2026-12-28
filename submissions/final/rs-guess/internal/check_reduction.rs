// Compare the compact prover with direct dense folds on one segment.
// All 4096 states fit locally, including the 384 inactive states at the end.
#![allow(dead_code)]
use primitives::field::F128 as F;
type State = [u64; 25];
type Row = [F; 5];
type Poly = Row;
const Z: F = F::ZERO;
const O: F = F::ONE;
const EMPTY: Row = [Z; 5];
const N: usize = 4096;
include!("acc.rs");
include!("sponge.rs");

fn check_sponge<const INV: bool>() {
    let weights = (0..512)
        .map(|i| std::array::from_fn(|j| F::new((1 + i + 5 * j) as u64, (9 * i + 3 * j) as u64)))
        .collect();
    let mut table = Table::new(weights);
    let mut dense = vec![EMPTY; N * ROWS];
    for (n, state) in table.raw.iter_mut().enumerate() {
        if active(n) {
            for (i, word) in state.iter_mut().enumerate() {
                *word = ((25 * n + i) as u64).wrapping_mul(0x9e3779b97f4a7c15);
                for z in 0..64 {
                    dense[n * ROWS + i / 5 * 64 + z][i % 5] = F::new(*word >> z & 1, 0);
                }
            }
        }
    }
    for j in 0..N.ilog2() as usize {
        let suffix: Vec<_> = (0..(N >> (j + 1)) as u64).map(|k| F::new(k * 5 + 10, k + 1)).collect();
        let mut got = EMPTY;
        table.add::<INV>(j, &suffix, &mut got);
        let mut expected = EMPTY;
        let t = F::new(j as u64 + 1, 19);
        for (i, e) in suffix.into_iter().enumerate() {
            let mut line = EMPTY;
            for k in 0..ROWS {
                let w = &table.weights[k];
                let a = dense[2 * i * ROWS + k];
                let b = dense[(2 * i + 1) * ROWS + k];
                columns::<INV>(&a, &b, w, w, &mut line);
                dense[i * ROWS + k] = std::array::from_fn(|x| mix(a[x], b[x], t));
            }
            for k in 0..5 {
                expected[k] += e * line[k];
            }
        }
        assert_eq!(got, expected, "round {j}, inverse={INV}");
        dense.truncate(dense.len() / 2);
        table.bind(j, t);
        if j > 0 {
            assert!(table.data == dense, "fold {j}, inverse={INV}");
        }
    }
}

fn main() {
    parallel::set_num_threads(2);
    parallel::init();
    check_sponge::<false>();
    check_sponge::<true>();
    for bits in 0..=16 {
        let point: Vec<_> = (0..bits).map(|i| F::new(i * 7 + 1, i + 5)).collect();
        let data: Vec<_> = (0..2 << bits).map(|k| F::new(1 + k * 17, 23 * k)).collect();
        let mut expected = [Z; 2];
        for (k, x) in eq(&point).into_iter().enumerate() {
            expected[0] += x * data[2 * k];
            expected[1] += x * data[2 * k + 1];
        }
        assert_eq!(expected, weighted_pair(&data, &point));
    }
    println!("Forward and inverse sponge folds and accumulator dot products match the dense reference.");
}

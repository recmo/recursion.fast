//! Terminal domain sizes, row layout and first-eligible search bounds.
use r3core::open6::balanced::{Block, Level};

pub(super) const SUFFIX: usize = 5 * 16;
pub(super) const QUERY_BITS: [usize; 3] = [35, 37, 34];
pub(super) const N: [usize; 3] = [1 << 23, 1 << 23, 12 << 18];
pub(super) const ROW: usize = 256;

const fn layer(
    i: usize,
    k: usize,
    height: usize,
    queries: usize,
    query_t: u64,
    blocks: &'static [Block],
) -> Level {
    assert!(N[i] <= 1 << height && N[i] > 1 << (height - 1));
    Level {
        log_k: k,
        folds: 4,
        height,
        queries,
        query_t,
        row_bytes: ROW,
        blocks,
    }
}
// Reserve 1895 units of 2^-139 after the 120-bit profile's fullBad debit.
pub(super) const fn threshold(price: u64) -> u64 {
    (1895u64 << 53) / price
}
const fn thresholds([a, b, c, d]: [u64; 4]) -> [u64; 4] {
    [threshold(a), threshold(b), threshold(c), threshold(d)]
}

const fn block(seed: u64, fold: &'static [u64; 4]) -> Block {
    Block {
        active: &[6, 7, 8, 9],
        seed: threshold(seed),
        fold,
    }
}

pub(super) const LEVELS: [Level; 3] = [
    layer(
        0,
        15,
        23,
        17,
        267698353477,
        &[block(6889, &thresholds([8286, 9846, 13152, 13267]))],
    ),
    layer(
        1,
        11,
        23,
        11,
        917411716447,
        &[block(128, &thresholds([139, 156, 211, 259]))],
    ),
    layer(
        2,
        7,
        22,
        9,
        1053867546472,
        &[block(11, &thresholds([15, 17, 23, 30]))],
    ),
];

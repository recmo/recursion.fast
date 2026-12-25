//! Pack the retained private cells and route the free pages to the row suffix.
use super::{
    layout, stack,
    typed::{Matrix, Witness},
};

pub const SUFFIX: usize = 5 * 16;

pub fn pages() -> [usize; layout::COUNT] {
    std::array::from_fn(|i| {
        let p = match layout::packed(i) {
            p @ 157..180 => p + 12,
            p @ 180..192 => p - 23,
            p => p,
        };
        (p & 3) | ((p >> 4) << 2) | ((p & 12) << 4)
    })
}

pub fn project(matrix: Matrix, mut w: Witness, q: &mut [u64]) -> (Matrix, Witness) {
    drop(matrix);
    // Sources are strictly increasing. Each read is at or beyond its
    // destination, so earlier writes cannot clobber a later input.
    let keep = include_bytes!("keep.bin");
    for (dst, bytes) in keep.chunks_exact(4).enumerate() {
        let src = u32::from_le_bytes(bytes.try_into().unwrap()) as usize;
        assert!(src >= dst);
        w.z[dst] = w.z[src];
    }
    w.z[keep.len() / 4..17 * stack::PAGE].fill(0);
    w.z[48 * stack::PAGE..53 * stack::PAGE].fill(0);
    stack::place(q, &w.z[..stack::WORDS]);
    let reduced = Matrix::decode_terms(include_bytes!("reduced.bin"), 1988475);
    assert!(reduced.violations(&w.z).is_empty());
    (reduced, w)
}

#[test]
fn compact_layout() {
    let map = pages();
    let inverse = layout::inverse(&map);
    for (i, &p) in map.iter().enumerate() {
        assert_eq!(inverse[p], i);
        let live = matches!(layout::packed(i), 0..157 | 180..192);
        if live {
            assert!((p >> 2) & 15 < 11);
        }
    }
    assert_eq!(super::wire::FRONT, 5800);
    assert_eq!(super::wire::FIXED - (17 * SUFFIX + 21 * 8 - 48), 18840);
}

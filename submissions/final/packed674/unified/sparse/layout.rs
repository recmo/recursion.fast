//! A permutation of complete 4,096-word K pages. Relocate the physical
//! witness and *all* weights together, after the virtual reductions.
pub const PAGE: usize = 4096;
pub const COUNT: usize = 256;
pub fn packed(p: usize) -> usize {
    match p {
        0..94 | 96..169 => p,
        254..256 => p - 160,
        170..181 => p - 1,
        232..241 => p - 52,
        248..251 => p - 59,
        // Move every unused page too. No projection is needed to invert.
        94..96 => p + 98,
        169 => 194,
        181..232 => p + 14,
        241..248 => p + 5,
        251..254 => p + 2,
        _ => panic!("page out of range"),
    }
}

// The bridge accesses 16 successive 16K pages per codeword row.
// Place the 16 empty pages at positions 12..16 of every group.
fn transpose(p: usize) -> usize {
    (p & 0x0f) | ((p & 0xc0) >> 2) | ((p & 0x30) << 2)
}

pub fn map() -> [usize; COUNT] {
    std::array::from_fn(|p| transpose(packed(p)))
}

pub fn inverse(m: &[usize; COUNT]) -> [usize; COUNT] {
    let mut inv = [COUNT; COUNT];
    for (p, &dst) in m.iter().enumerate() {
        assert_eq!(inv[dst], COUNT);
        inv[dst] = p;
    }
    inv
}

pub fn apply<T: Copy>(m: &[usize; COUNT], data: &[T]) -> Vec<T> {
    assert_eq!(data.len() % COUNT, 0);
    let stride = data.len() / COUNT;
    let mut result = vec![data[0]; data.len()];
    for (p, &dst) in m.iter().enumerate() {
        result[dst * stride..(dst + 1) * stride]
            .copy_from_slice(&data[p * stride..(p + 1) * stride]);
    }
    result
}

pub fn compact(row: &[u8]) -> Option<&[u8]> {
    (row.len() == 256 && row[192..].iter().all(|&x| x == 0)).then(|| &row[..192])
}

pub fn restore(bytes: &[u8]) -> Option<[u8; 256]> {
    if bytes.len() != 192 {
        return None;
    }
    let mut row = [0; 256];
    row[..192].copy_from_slice(bytes);
    Some(row)
}

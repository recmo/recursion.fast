//! Transport only. Transcript absorption always uses restored 64-bit nonces
//! and 256-byte L0 rows. The last two front bytes are unused in this version.
use super::F64;
use super::layout;
const FRONT: usize = 6208;
const WIDTHS: [usize; 21] = [
    21, 9, 21, 21, 21, 21, 14, 39, 11, 15, 15, 15, 15, 11, 39, 11, 12, 12, 12, 12, 37,
];
const PACKED: usize = 48;

fn offsets([a, b, _]: [usize; 3]) -> [usize; 21] {
    let p = 7424 + a * 256;
    let q = p + 1032 + b * 256;
    [
        6240,
        6392,
        6560,
        6760,
        6976,
        7208,
        7312,
        7416,
        p,
        p + 168,
        p + 368,
        p + 584,
        p + 816,
        p + 920,
        p + 1024,
        q,
        q + 168,
        q + 368,
        q + 584,
        q + 816,
        q + 2936,
    ]
}

fn fixed([a, b, c]: [usize; 3]) -> usize {
    7424 + 256 * a + 1032 + 256 * b + 2944 + 240 * c
}

fn read_nonce(pi: &[u8], off: usize) -> u64 {
    u64::from_le_bytes(pi[off..off + 8].try_into().unwrap())
}

pub fn encode(pi: &[u8], counts: [usize; 3], sparse: bool) -> Option<Vec<u8>> {
    if pi.len() < fixed(counts) || pi[FRONT - 1] != 0 {
        return None;
    }
    let mut bits = [0u8; PACKED];
    let mut j = 0;
    let offsets = offsets(counts);
    let mut fit = true;
    for (p, n) in offsets.into_iter().zip(WIDTHS) {
        let x = read_nonce(pi, p);
        fit &= x < (1u64 << n);
        for b in 0..n {
            bits[j / 8] |= (((x >> b) & 1) as u8) << (j % 8);
            j += 1;
        }
    }
    assert_eq!(j, PACKED * 8);
    let mut out = pi[..FRONT].to_vec();
    out[FRONT - 1] = fit as u8;
    if fit {
        out.extend_from_slice(&bits);
    }
    let mut i = FRONT;
    for p in offsets {
        out.extend_from_slice(&pi[i..p]);
        if !fit {
            out.extend_from_slice(&pi[p..p + 8]);
        }
        i = p + 8;
        if sparse && i == 7424 {
            for _ in 0..counts[0] {
                out.extend_from_slice(layout::compact(&pi[i..i + 256])?);
                i += 256;
            }
        }
    }
    out.extend_from_slice(&pi[i..]);
    Some(out)
}

pub fn decode(pi: &[u8], counts: [usize; 3], sparse: bool) -> Option<Vec<u8>> {
    let mut out = pi.get(..FRONT)?.to_vec();
    let fit = match out[FRONT - 1] {
        0 => false,
        1 => true,
        _ => return None,
    };
    out[FRONT - 1] = 0;
    let mut rest = &pi[FRONT..];
    let bits;
    (bits, rest) = rest.split_at_checked(if fit { PACKED } else { 0 })?;
    let mut j = 0;
    for (p, n) in offsets(counts).into_iter().zip(WIDTHS) {
        let data;
        (data, rest) = rest.split_at_checked(p - out.len())?;
        out.extend_from_slice(data);
        if fit {
            let mut x = 0u64;
            for b in 0..n {
                x |= (((bits[j / 8] >> (j % 8)) & 1) as u64) << b;
                j += 1;
            }
            out.extend_from_slice(&x.to_le_bytes());
        } else {
            let x;
            (x, rest) = rest.split_at_checked(8)?;
            out.extend_from_slice(x);
        }
        if sparse && out.len() == 7424 {
            for _ in 0..counts[0] {
                let row;
                (row, rest) = rest.split_at_checked(192)?;
                out.extend_from_slice(&layout::restore(row)?);
            }
        }
    }
    out.extend_from_slice(rest);
    if out.len() < fixed(counts) {
        return None;
    }
    Some(out)
}

pub fn check(pi: &[u8], mut trace: &[u8], rows: &[F64]) {
    const COUNTS: [usize; 3] = [18, 13, 10];
    let mut queries = vec![];
    while !trace.is_empty() {
        let n = read_nonce(trace, 0) as usize;
        if !matches!(n, 16 | 69 | 261) {
            queries.push(&trace[8..8 + n]);
        }
        trace = &trace[40 + n..];
    }
    assert_eq!(queries.len(), 337);
    let at = [
        2, 211, 212, 218, 223, 227, 229, 260, 264, 265, 271, 276, 280, 282, 313, 316, 317, 323,
        328, 332, 335,
    ];
    for (p, i) in offsets(COUNTS).into_iter().zip(at) {
        let q = queries[i];
        assert_eq!(&pi[p..p + 8], &q[q.len() - 8..]);
    }
    let short = encode(pi, COUNTS, false).unwrap();
    assert_eq!(short.len() + 120, pi.len());
    assert_eq!(decode(&short, COUNTS, false).unwrap(), pi);
    assert!(encode(pi, COUNTS, true).is_none());
    println!(
        "21 opening nonces match actual trace. Original {} bytes, nonce-only codec {} bytes",
        pi.len(),
        short.len()
    );
    // Geometry and codec test only. The original Merkle paths do not
    // authenticate these new rows. A live proof needs a new commitment.
    for counts in [COUNTS, [17, 12, 10], [17, 12, 9]] {
        let mut body = vec![0; fixed(counts) + 4096];
        for (i, x) in body.iter_mut().enumerate() {
            *x = (i * 173 + 19) as u8;
        }
        body[FRONT - 1] = 0;
        for (off, n) in offsets(counts).into_iter().zip(WIDTHS) {
            body[off..off + 8].copy_from_slice(&((1u64 << n) - 1).to_le_bytes());
        }
        for (i, x) in rows[..32 * counts[0]].iter().enumerate() {
            body[7424 + 8 * i..7432 + 8 * i].copy_from_slice(&x.0.to_le_bytes());
        }
        let mut enc = encode(&body, counts, true).unwrap();
        assert_eq!(enc.len() + 120 + counts[0] * 64, body.len());
        assert_eq!(decode(&enc, counts, true).unwrap(), body);
        assert!(decode(&enc[..enc.len() - 4097], counts, true).is_none());
        enc[FRONT - 1] = 2;
        assert!(decode(&enc, counts, true).is_none());
        for off in offsets(counts) {
            let mut overflow = body.clone();
            overflow[off..off + 8].fill(0xff);
            let enc = encode(&overflow, counts, true).unwrap();
            assert_eq!(enc.len() + counts[0] * 64, body.len());
            assert_eq!(decode(&enc, counts, true).unwrap(), overflow);
        }
        println!(
            "{counts:?} round trip, {} bytes saved, each overflow fallback checked",
            counts[0] * 64 + 120
        );
    }
}

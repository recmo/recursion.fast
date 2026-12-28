use super::*;
use std::collections::{BTreeMap, BTreeSet};

pub struct Tree {
    pub nodes: Vec<Digest>,
    coefficients: Vec<E>,
    points: Vec<F64>,
}
fn prepare_columns(i: usize, f: &[E]) -> b::crt::Prepared {
    let k = 1 << LEVELS[i].log_k;
    assert_eq!(f.len(), 16 * k);
    let cols: Vec<Vec<F64>> = (0..32)
        .map(|j| {
            f.chunks_exact(16)
                .map(|v| F64(v[j / 2].to_limbs()[j % 2]))
                .collect()
        })
        .collect();
    b::crt::Prepared::new(&cols)
}

fn prepare(o: &dyn Oracle, i: usize, f: &[E]) -> (b::crt::Prepared, Vec<F64>) {
    let prep = prepare_columns(i, f);
    let mut pts = vec![F64::ZERO; N[i]];
    domain::fill(o, i, 0, &mut pts).unwrap();
    (prep, pts)
}

fn width(i: usize, node: usize) -> usize {
    let depth = node.ilog2() as usize;
    if depth == 0 {
        return 32;
    }
    let left = LEVELS[i].height - depth;
    if i == 0 && left < 3 {
        29
    } else if left < [6, 3, 2][i] {
        30
    } else {
        31
    }
}
fn leaf(i: usize, p: usize) -> usize {
    let full = 1 << LEVELS[i].height;
    let deep = 2 * N[i] - full;
    if p < deep { full + p } else { N[i] + p - deep }
}
fn header(buf: &mut Vec<u8>, i: usize, node: usize) {
    // #674 BipartiteMerkle.hdr5, logCapBits 120. At the ragged
    // boundary use the actual depth of each leaf.
    let tag = if node >= N[i] { 0xe0 } else { 0xf0 };
    buf.push(tag + (32 - width(i, node)) as u8);
    buf.extend_from_slice(&(((i << 29) + node) as u32).to_le_bytes());
}
fn row_bytes(row: &[F64], buf: &mut Vec<u8>) {
    for x in row {
        buf.extend_from_slice(&x.0.to_le_bytes());
    }
}
fn pair(buf: &mut Vec<u8>, i: usize, node: usize, l: &Digest, r: &Digest) {
    let w = width(i, 2 * node);
    for a in [l, r] {
        buf.extend_from_slice(&a[..24]);
        buf.resize(buf.len() + 32 - w, 0);
        buf.extend_from_slice(&a[24 + 32 - w..]);
    }
    header(buf, i, node);
}
fn path(i: usize, pos: &[usize]) -> Vec<usize> {
    let mut live: BTreeSet<_> = pos.iter().map(|&p| leaf(i, p)).collect();
    let mut path = vec![];
    while let Some(node) = live.pop_last() {
        if node == 1 {
            break;
        }
        if !live.remove(&(node ^ 1)) {
            path.push(node ^ 1);
        }
        live.insert(node / 2);
    }
    path
}
pub fn positions(o: &dyn Oracle, i: usize, mut hash: Digest) -> (Vec<usize>, Digest) {
    let mut pos = Vec::new();
    let mut first = true;
    loop {
        let mut bytes = hash;
        if first {
            bytes[16..24].copy_from_slice(&hash[24..32]);
        }
        for chunk in bytes[..if first { 24 } else { 32 }].chunks_exact(5) {
            let mut raw = [0; 8];
            raw[..5].copy_from_slice(chunk);
            pos.push(((u64::from_le_bytes(raw) as u128 * N[i] as u128) >> 40) as usize);
            if pos.len() == LEVELS[i].queries {
                return (pos, hash);
            }
        }
        hash = o.ask(&hash);
        first = false;
    }
}
// This is the serialized opening width. The fold always uses the full row,
// and only the final opening reconstructs its last extension-field element.
pub(super) const fn opening_bytes(i: usize) -> usize {
    LEVELS[i].row_bytes - if i == 2 { 16 } else { 0 }
}

impl Tree {
    // Folding consumes the message. Keep its coefficients, not the much
    // larger CRT plan, and evaluate only the requested rows in query order.
    pub fn opened_rows(&self, i: usize, pos: &[usize]) -> Vec<[F64; 32]> {
        let k = 1 << LEVELS[i].log_k;
        parallel::map_collect(pos.len(), |j| {
            let x = self.points[pos[j]];
            let mut row = [F64::ZERO; 32];
            for (cs, z) in self
                .coefficients
                .chunks_exact(16)
                .zip(b::basis(E::from(x), k))
            {
                // Both supported bases take base-field values at base-field points.
                debug_assert_eq!(z.c1, 0);
                for (pair, c) in row.chunks_exact_mut(2).zip(cs) {
                    pair[0] += F64(c.c0) * F64(z.c0);
                    pair[1] += F64(c.c1) * F64(z.c0);
                }
            }
            row
        })
    }
    pub fn open(&self, i: usize, pos: &[usize], rows: &[[F64; 32]]) -> Vec<u8> {
        let mut result = vec![];
        for row in rows {
            row_bytes(&row[..opening_bytes(i) / 8], &mut result);
        }
        for node in path(i, pos) {
            result.extend_from_slice(&self.nodes[node][..24]);
            result.extend_from_slice(&self.nodes[node][56 - width(i, node)..]);
        }
        result
    }
}
fn take<'a>(input: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
    let (a, b) = input.split_at_checked(n)?;
    *input = b;
    Some(a)
}
pub fn check(
    o: &dyn Oracle,
    i: usize,
    pos: &[usize],
    root: Digest,
    fold: &b::Folded,
    high: &[E],
    input: &mut &[u8],
    paths: &mut &[u8],
) -> Option<Vec<(F64, E)>> {
    let mut rows = Vec::new();
    let mut live = BTreeMap::new();
    for &p in pos {
        let x = domain::point(o, i, p)?.0;
        let mut data = take(input, opening_bytes(i))?.to_vec();
        let mut row = data
            .chunks_exact(16)
            .map(|s| E::from_limbs(codec::get_e(s)))
            .collect::<Vec<_>>();
        // The last lane enters the affine fold with coefficient one.
        if i == 2 {
            row.push(E::ZERO);
            let last = dot(&b::basis(E::from(x), high.len()), high)
                + b::fold_row(x, &row, &fold.challenges)?;
            row[15] = last;
            codec::put_e(&mut data, last.to_limbs());
        }
        rows.push((x, b::fold_row(x, &row, &fold.challenges)?));
        let id = leaf(i, p);
        // The fold still consumes the full logical row. Only its canonical
        // zero suffix may be omitted from the signed oracle query.
        let keep = leaf_bytes(i);
        if data[keep..].iter().any(|&b| b != 0) {
            return None;
        }
        data.truncate(keep);
        header(&mut data, i, id);
        let digest = o.ask(&data);
        if live.insert(id, digest).is_some_and(|old| old != digest) {
            return None;
        }
    }
    while let Some((id, d)) = live.pop_last() {
        if id == 1 {
            return (d == root && live.is_empty()).then_some(rows);
        }
        let sibling = if let Some(other) = live.remove(&(id ^ 1)) {
            other
        } else {
            let w = width(i, id);
            let mut h = [0; 32];
            h[..24].copy_from_slice(take(paths, 24)?);
            h[56 - w..].copy_from_slice(take(paths, w - 24)?);
            h
        };
        let (left, right) = if id % 2 == 0 {
            (d, sibling)
        } else {
            (sibling, d)
        };
        let mut data = vec![];
        pair(&mut data, i, id / 2, &left, &right);
        live.insert(id / 2, o.ask(&data));
    }
    None
}

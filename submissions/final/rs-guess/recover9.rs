// The sparse encoder leaves the final polynomial in place. The nine
// missing words are recovered before the original reader hashes it.
use super::*;

pub(super) const HIGH: usize = wire::L2 + 824;
const POS: usize = HIGH + 64 * 16;
const POLY_BYTES: usize = 101 * 16;

pub(super) fn restore(samples: &[b::Sample], poly: &mut [E]) -> Option<()> {
    if samples.len() != 9 || poly.len() != 101 {
        return None;
    }
    poly[64..73].fill(E::ZERO);
    let mut m = [[E::ZERO; 10]; 9];
    for (row, s) in m.iter_mut().zip(samples) {
        if !s.weights.is_empty() {
            return None;
        }
        let basis = b::basis(s.z, poly.len());
        row[..9].copy_from_slice(&basis[64..73]);
        row[9] = s.target + s.evaluate(poly);
    }
    for i in 0..9 {
        if m[i][i] == E::ZERO {
            return None;
        }
        let inv = m[i][i].inv();
        for j in i + 1..10 {
            m[i][j] = m[i][j] * inv;
        }
        for k in i + 1..9 {
            for j in i + 1..10 {
                m[k][j] = m[k][j] + m[k][i] * m[i][j];
            }
        }
    }
    for i in (0..9).rev() {
        let mut y = m[i][9];
        for j in i + 1..9 {
            y += m[i][j] * poly[64 + j];
        }
        poly[64 + i] = y;
    }
    samples.iter().all(|s| s.target == s.evaluate(poly)).then_some(())
}

pub(super) fn encode(mut sparse: Vec<u8>, trace: &fs6::Trace) -> Option<Vec<u8>> {
    let poly = sparse.get(HIGH..HIGH + POLY_BYTES)?;
    let mut matches = trace.iter().filter(|(q, _)| q.get(32..) == Some(poly));
    let tag = matches.next()?.1;
    if matches.next().is_some() {
        return None;
    }
    sparse.splice(POS..POS + 9 * 16, tag);
    Some(sparse)
}

#[test]
fn round_trip_and_singular() {
    let p: Vec<_> = (0..101).map(|i| E::new(i + 1, 3 * i + 7)).collect();
    let mut ss: Vec<_> = (0..9).map(|i| {
        let mut s = b::Sample::from_draws(E::new(700 + i, 50 * i + 1), vec![]);
        s.target = s.evaluate(&p);
        s
    }).collect();
    let mut t = p.clone();
    t[64..73].fill(E::ZERO);
    assert_eq!(restore(&ss, &mut t), Some(()));
    assert_eq!(t, p);
    ss[8] = ss[0].clone();
    assert_eq!(restore(&ss, &mut t), None);
    let raw: Vec<_> = (0..20000).map(|i| i as u8).collect();
    let trace = vec![(raw[HIGH-32..HIGH+POLY_BYTES].to_vec(), [42; 32])];
    let packed = encode(raw.clone(), &trace).unwrap();
    assert_eq!(packed.len(), raw.len()-112);
    assert_eq!(&packed[POS..POS+32], &[42; 32]);
    assert_eq!(&packed[POS+32..], &raw[POS+144..]);
}

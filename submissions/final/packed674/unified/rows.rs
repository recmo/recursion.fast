//! Keccak input blocks for the unary terminal replay. This constructs
//! witness rows. The typed verifier still has to constrain the transcript.
use crate::format::{wots_digits, Signed};
use crate::keccak::{keccak256, Digest};

fn absorb(rows: &mut Vec<u8>, message: &[u8]) -> Digest {
    rows.extend_from_slice(message);
    pad(rows);
    keccak256(message)
}

fn pad(rows: &mut Vec<u8>) {
    rows.push(1);
    rows.resize(rows.len().next_multiple_of(136), 0);
    *rows.last_mut().unwrap() |= 128;
}

pub const PARAMS: [u8;32] = [
    2,17,22,194,8,5,22,20,6,6,27,20,21,20,16,16,
    17,16,2,2,24,12,8,44,0,0,0,0,0,0,0,0,
];

pub fn header(vk: Digest, c: Digest, d: Digest, root: Digest, acc: &[u8;720]) -> Vec<u8> {
    let a = crate::keccak::node_stmt(&c,&d);
    let b = crate::keccak::leaf_stmt(&root,1<<17);
    [b"SUniWH02".as_slice(), &a, &b, &vk, &c, &d, &root, acc, &PARAMS].concat()
}

pub fn messages(s: &Signed, vk: Digest, f: Digest) -> Vec<u8> {
    assert_eq!(s.pi.len(), 166408);
    assert_eq!(&s.pi[..8], b"SUniWH02");
    assert_eq!(&s.pi[72..104], &vk);
    assert_eq!(&s.pi[920..952], &PARAMS);
    assert_eq!(s.tr.len(), 1585);
    assert_eq!(s.sig.ots.len(), 133);
    assert_eq!(s.sig.path.len(), 16);
    let mut rows = Vec::with_capacity(2560 * 136);
    rows.push(b'T');
    for (q, answer) in &s.tr {
        assert!(q.len() <= crate::format::QUERY_CAP);
        rows.extend_from_slice(&(q.len() as u64).to_le_bytes());
        rows.extend_from_slice(q);
        rows.extend_from_slice(answer);
    }
    assert_eq!(rows.len(), 279000);
    let m = keccak256(&rows);
    pad(&mut rows);
    assert_eq!(rows.len(), 2052 * 136);
    let idx = s.sig.idx;
    assert!(idx < 1 << 16);
    let mut key = vec![b'K'];
    key.extend_from_slice(&idx.to_le_bytes());
    for (i, (digit, mut x)) in wots_digits(&m).into_iter().zip(s.sig.ots.iter().copied()).enumerate() {
        for step in 0..3 {
            let mut msg = [0; 43];
            msg[0] = b'W';
            msg[1..9].copy_from_slice(&idx.to_le_bytes());
            msg[9] = i as u8;
            msg[10] = step as u8;
            msg[11..].copy_from_slice(&x);
            let next = absorb(&mut rows, &msg);
            if step >= digit {
                x = next;
            }
        }
        key.extend_from_slice(&x);
    }
    assert_eq!(rows.len(), 2451 * 136);
    let mut cur = absorb(&mut rows, &key);
    assert_eq!(rows.len(), 2483 * 136);
    for (bit, sibling) in s.sig.path.iter().enumerate() {
        let (l, r) = if idx >> bit & 1 == 0 { (&cur, sibling) } else { (sibling, &cur) };
        cur = absorb(&mut rows, &[b"M".as_slice(), l, r].concat());
    }
    assert_eq!(cur, vk);
    assert_eq!(rows.len(), 2499 * 136);
    let a = absorb(&mut rows, &[b"N".as_slice(), &s.pi[104..168]].concat());
    let b = absorb(&mut rows, &[b"L".as_slice(), &s.pi[168..200], &(1u64<<17).to_le_bytes()].concat());
    assert_eq!(&s.pi[8..40], &a);
    assert_eq!(&s.pi[40..72], &b);
    // The public BEEP header checks F directly (Terminal.bind_final).
    assert_eq!(crate::keccak::node_stmt(&a, &b), f);
    assert_eq!(rows.len(), 2501 * 136);
    rows.resize(2560 * 136, 0);
    rows
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{format, keccak::{leaf_stmt, node_stmt}};

    #[test]
    fn authentication_rows() {
        let tr: Vec<(Vec<u8>,Digest)> = include_str!("lengths.txt").lines().enumerate()
            .map(|(i,n)| (vec![i as u8; n.parse().unwrap()], [(i >> 8) as u8;32])).collect();
        let (vk,sig) = format::toy_sign(42,&format::trace_digest(&tr));
        let (c,d,root) = ([1;32],[2;32],[3;32]);
        let f = node_stmt(&node_stmt(&c,&d),&leaf_stmt(&root,1<<17));
        let mut pi = header(vk,c,d,root,&[0;720]);
        assert_eq!(pi.len(),952);
        pi.resize(166408,0);
        let mut s = Signed { pi,tr,sig };
        let rows = messages(&s,vk,f);
        assert_eq!(rows.len(),2560*136);
        assert_eq!(rows[0],b'T');
        assert_eq!(rows[2052*136],b'W');
        assert_eq!(rows[2451*136],b'K');
        assert_eq!(rows[2483*136],b'M');
        assert_eq!(rows[2499*136],b'N');
        assert_eq!(rows[2500*136],b'L');
        assert!(rows[2501*136..].iter().all(|&b| b==0));
        let mut wrong = f;
        wrong[0] ^= 1;
        assert!(std::panic::catch_unwind(|| messages(&s,vk,wrong)).is_err());
        s.tr[0].1[0] ^= 1;
        assert!(std::panic::catch_unwind(|| messages(&s,vk,f)).is_err());
    }
}

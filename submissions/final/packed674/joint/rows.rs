//! Reference message lanes for the joint 25/32 sponge layout.
//! The caller supplies both public statement preimages from the outer header.
use crate::format::{wots_digits, Signed};
use crate::keccak::{keccak256, Digest};

fn absorb(rows: &mut Vec<u8>, message: &[u8]) -> Digest {
    rows.extend_from_slice(message);
    rows.push(1);
    rows.resize(rows.len().next_multiple_of(136), 0);
    *rows.last_mut().unwrap() |= 128;
    keccak256(message)
}

pub fn messages(s: &Signed, vk: Digest, previous: Digest, root: Digest, n: u64) -> Vec<u8> {
    assert_eq!(s.pi.len(), 225256);
    assert_eq!(&s.pi[..8], b"SJoint01");
    assert_eq!(s.tr.len(), 2112);
    let (a, b) = s.pi[8..].split_at(95800);
    assert_eq!(&b[24..56], &root);
    assert_eq!(&b[16..24], &n.to_le_bytes());
    assert_eq!(n, 1 << 17);
    assert_eq!(&a[88..120], &vk);
    assert_eq!(&b[88..120], &vk);
    let mut rows = Vec::with_capacity(3200 * 136);
    let mut stream = vec![b'T'];
    for (i, (q, answer)) in s.tr.iter().enumerate() {
        if i == 886 {
            assert_eq!(stream.len(), 158064);
        }
        stream.extend_from_slice(&(q.len() as u64).to_le_bytes());
        stream.extend_from_slice(q);
        stream.extend_from_slice(answer);
    }
    assert_eq!(stream.len(), 374255);
    let m = absorb(&mut rows, &stream);
    assert_eq!(rows.len(), 2752 * 136);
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
    assert_eq!(rows.len(), 3151 * 136);
    let mut cur = absorb(&mut rows, &key);
    assert_eq!(rows.len(), 3183 * 136);
    for (bit, sibling) in s.sig.path.iter().enumerate() {
        let (l, r) = if idx >> bit & 1 == 0 { (&cur, sibling) } else { (sibling, &cur) };
        cur = absorb(&mut rows, &[b"M".as_slice(), l, r].concat());
    }
    assert_eq!(cur, vk);
    let stmt = absorb(&mut rows, &[b"N".as_slice(), &a[56..88], &a[24..56]].concat());
    assert_eq!(stmt, previous);
    assert_eq!(rows.len(), 3200 * 136);
    rows
}

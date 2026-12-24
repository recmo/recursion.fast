//! Request-local input decoder. This validates framing and signatures only.
//! The unified relation must separately enforce both child verifier replays.
use super::{format, node_stmt, leaf_stmt, Digest};

struct Words<'a>(&'a [u8]);

impl<'a> Words<'a> {
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let (prefix, rest) = self.0.split_at_checked(n)?;
        self.0 = rest;
        Some(prefix)
    }

    fn word(&mut self) -> Option<usize> {
        usize::try_from(u64::from_le_bytes(self.take(8)?.try_into().ok()?)).ok()
    }

    fn string(&mut self) -> Option<&'a [u8]> {
        let n = self.word()?;
        if n > format::QUERY_CAP { return None; }
        let bytes = self.take(n)?;
        self.take(n.next_multiple_of(8) - n)?.iter().all(|&b| b == 0).then_some(bytes)
    }

    fn child(&mut self, vk: &Digest, size: usize, queries: usize) -> Option<format::Signed> {
        let pi = self.string()?;
        if pi.len() != size || self.word()? != queries || &pi[..8] != b"Slvm4\0\0\x02"
            || &pi[88..120] != vk { return None; }
        let mut tr = Vec::with_capacity(queries);
        for _ in 0..queries {
            tr.push((self.string()?.to_vec(), self.take(32)?.try_into().ok()?));
        }
        let sig = format::from_sig_bytes(self.take(8 + 32*(format::WOTS_LEN + format::SIG_HEIGHT))?);
        format::sig_ok(vk, &format::trace_digest(&tr), &sig)
            .then(|| format::Signed { pi: pi.to_vec(), tr, sig })
    }
}

pub struct Children {
    pub c: Digest,
    pub d: Digest,
    pub pc: format::Signed,
    pub pd: format::Signed,
}

fn node(pi: &[u8], vk: &Digest, a: &Digest) -> Option<Children> {
    let mut r = Words(pi);
    if pi.len() > 1 << 20 || r.word()? != 1 { return None; }
    let c = r.take(32)?.try_into().ok()?;
    let d = r.take(32)?.try_into().ok()?;
    if &node_stmt(&c, &d) != a { return None; }
    let pc = r.child(vk, 95800, 886)?;
    let pd = r.child(vk, 129448, 1226)?;
    if !r.0.is_empty() || !matches!(pc.pi[8], 1 | 2) || pc.pi[9..24] != [0;15]
        || pd.pi[8..16] != [0;8] || pd.pi[16..24] != 131072u64.to_le_bytes()
        || c != node_stmt(pc.pi[56..88].try_into().ok()?, pc.pi[24..56].try_into().ok()?)
        || d != leaf_stmt(pd.pi[24..56].try_into().ok()?, 131072) { return None; }
    Some(Children { c, d, pc, pd })
}

pub fn read(file: &[u8], vk: &Digest, a: &Digest) -> Option<Children> {
    if file.len() > (1 << 20) + 4792 { return None; }
    let p = format::from_file(file)?;
    if !p.tr.is_empty() || !format::sig_ok(vk, &format::trace_digest(&p.tr), &p.sig) {
        return None;
    }
    node(&p.pi, vk, a)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn signed_children_round_trip() {
        let dir = std::path::PathBuf::from(std::env::var_os("RF_CHECKPOINT_FIXTURE").unwrap());
        let load = |i| format::from_file(&std::fs::read(dir.join(format!("proof-{i}.bin"))).unwrap()).unwrap();
        let pc = load(2);
        let pd = load(1);
        let (vk, mut pi) = crate::handoff(&pc, &pd);
        let statements = std::fs::read(dir.join("statements")).unwrap();
        let c = statements[32..64].try_into().unwrap();
        let d = statements[..32].try_into().unwrap();
        let a = node_stmt(&c, &d);
        let w = node(&pi, &vk, &a).unwrap();
        assert_eq!((w.c,w.d,w.pc,w.pd), (c,d,pc,pd));
        assert_eq!(pi.len(), 609160);
        assert!(node(&pi, &vk, &c).is_none());
        assert!(node(&pi, &[0;32], &a).is_none());
        for i in [0,8,40,72,80,80+95800,80+95800+8,pi.len()-1] {
            pi[i] ^= 1;
            assert!(node(&pi, &vk, &a).is_none());
            pi[i] ^= 1;
        }
        assert!(node(&pi[..pi.len()-1], &vk, &a).is_none());
        pi.push(0);
        assert!(node(&pi, &vk, &a).is_none());
    }
}

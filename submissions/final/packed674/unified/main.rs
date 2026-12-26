//! Step 15 only. The existing driver has produced the fresh leaf and
//! still owns both signed files. Send their canonical witness words.
#![allow(dead_code)]
use fs6::oracle;
mod checkpoint;
mod rows;
mod format;
mod keccak;
mod service;
use std::io::Write;
use keccak::{Digest, leaf_stmt, node_stmt};

#[repr(C)]
struct Bytes {
    cap: usize,
    ptr: *const u8,
    len: usize,
}

impl Bytes {
    unsafe fn parse(&self) -> format::Signed {
        assert!(self.len <= self.cap && self.len <= 1 << 20);
        format::from_file(unsafe { std::slice::from_raw_parts(self.ptr, self.len) })
            .expect("malformed native file")
    }
}

fn string(out: &mut Vec<u8>, bytes: &[u8]) {
    out.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
    out.extend_from_slice(bytes);
    out.resize(out.len().next_multiple_of(8), 0);
}

fn signed_words(out: &mut Vec<u8>, p: &format::Signed, vk: &Digest) {
    assert!(p.tr.len() <= 16384);
    assert!(format::sig_ok(vk, &format::trace_digest(&p.tr), &p.sig));
    string(out, &p.pi);
    out.extend_from_slice(&(p.tr.len() as u64).to_le_bytes());
    for (q, a) in &p.tr {
        assert!(q.len() <= format::QUERY_CAP);
        string(out, q);
        out.extend_from_slice(a);
    }
    format::put_sig(out, &p.sig);
}

fn handoff(pc: &format::Signed, pd: &format::Signed) -> (Digest, Vec<u8>) {
    assert_eq!((pc.pi.len(), pc.tr.len()), (95800, 886));
    assert_eq!((pd.pi.len(), pd.tr.len()), (129448, 1226));
    assert_eq!(&pc.pi[..8], b"Slvm4\0\0\x02");
    assert_eq!(&pd.pi[..8], &pc.pi[..8]);
    assert!(matches!(pc.pi[8], 1 | 2));
    assert_eq!(&pc.pi[9..24], &[0; 15]);
    assert_eq!(&pd.pi[8..16], &[0; 8]);
    assert_eq!(&pd.pi[16..24], &131072u64.to_le_bytes());
    let vk: Digest = pc.pi[88..120].try_into().unwrap();
    assert_eq!(&pd.pi[88..120], &vk);
    let c = node_stmt(pc.pi[56..88].try_into().unwrap(), pc.pi[24..56].try_into().unwrap());
    let d = leaf_stmt(pd.pi[24..56].try_into().unwrap(), 131072);
    let mut pi = Vec::with_capacity(610000);
    pi.extend_from_slice(&1u64.to_le_bytes());
    pi.extend_from_slice(&c);
    pi.extend_from_slice(&d);
    signed_words(&mut pi, pc, &vk);
    signed_words(&mut pi, pd, &vk);
    assert!(pi.len() <= 1 << 20);
    (vk, pi)
}

// Both borrowed descriptors point to the pinned serializer's Vec<u8>s.
// The assembly exits this request after writing the signed proof.
#[unsafe(no_mangle)]
unsafe extern "C" fn handoff_finish(l: &Bytes, r: &Bytes) -> ! {
    let (vk, pi) = unsafe { handoff(&l.parse(), &r.parse()) };
    let signer = service::Service::connect(&std::env::var("RF_ORACLE").unwrap()).unwrap();
    let (answers, sig) = signer.sign(&[]);
    assert!(answers.is_empty());
    let tr = vec![];
    assert!(format::sig_ok(&vk, &format::trace_digest(&tr), &sig));
    let out = format::to_file(&format::Signed { pi, tr, sig });
    std::fs::write("proof.bin", out).unwrap();
    println!("done");
    std::io::stdout().flush().unwrap();
    std::process::exit(0)
}

fn main() {}

#[test]
fn signed_children_round_trip() {
    use checkpoint::node;
    let dir = std::path::PathBuf::from(std::env::var_os("RF_CHECKPOINT_FIXTURE").unwrap());
    let load = |i| format::from_file(&std::fs::read(dir.join(format!("proof-{i}.bin"))).unwrap()).unwrap();
    let pc = load(2);
    let pd = load(1);
    let (vk, mut pi) = handoff(&pc, &pd);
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

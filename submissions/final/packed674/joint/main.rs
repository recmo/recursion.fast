//! Diagnostic joint prover. Both component arguments are unsigned inside
//! the packet. One service signature authenticates the ordered trace.
#![allow(dead_code)]
use fs6::oracle;
use std::io::Write;
mod format;
mod keccak;
mod service;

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

fn combine(left: format::Signed, right: format::Signed) -> (Vec<u8>, fs6::Trace) {
    assert_eq!((left.pi.len(), left.tr.len()), (95800, 886));
    assert_eq!((right.pi.len(), right.tr.len()), (129448, 1226));
    assert_eq!(&left.pi[..8], b"Slvm4\0\0\x02");
    assert_eq!(&right.pi[..8], &left.pi[..8]);
    assert!(matches!(left.pi[8], 1 | 2));
    assert_eq!(&left.pi[9..24], &[0; 15]);
    assert_eq!(&right.pi[8..16], &[0; 8]);
    assert_eq!(&right.pi[16..24], &131072u64.to_le_bytes());
    assert_eq!(&right.pi[88..120], &left.pi[88..120]);
    let mut pi = Vec::with_capacity(225256);
    pi.extend_from_slice(b"SJoint01");
    pi.extend_from_slice(&left.pi);
    pi.extend_from_slice(&right.pi);
    let mut tr = left.tr;
    tr.extend(right.tr);
    (pi, tr)
}

// The two Vec<u8> descriptors and their storage belong to the pinned
// assembly. They are only borrowed until the final request exits.
#[unsafe(no_mangle)]
unsafe extern "C" fn joint_finish(l: &Bytes, r: &Bytes) -> ! {
    let (pi, tr) = unsafe { combine(l.parse(), r.parse()) };
    let vk = pi[96..128].try_into().unwrap();
    let signer = service::Service::connect(&std::env::var("RF_ORACLE").unwrap()).unwrap();
    let qs: Vec<_> = tr.iter().map(|(q, _)| q.as_slice()).collect();
    let (answers, sig) = signer.sign(&qs);
    assert!(answers.iter().eq(tr.iter().map(|(_, a)| a)));
    assert!(format::sig_ok(&vk, &format::trace_digest(&tr), &sig));
    let out = format::to_file(&format::Signed { pi, tr, sig });
    std::fs::write("proof.bin", out).unwrap();
    println!("done");
    std::io::stdout().flush().unwrap();
    std::process::exit(0)
}

fn main() {}

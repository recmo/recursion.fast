use r3typed::{qbin, circuit::{REC_BASE, Src}, witness::{self, Aux}};
use primitives::field::{F128 as E, F64};
use std::path::Path;

pub fn generate(q: &mut [u64], header: &[u8;104], setup: &Path) -> Vec<u64> {
    let a = project(q, header, setup, false, &[]);
    project(q, header, setup, true, &a);
    a
}

fn project(q: &mut [u64], header: &[u8;104], setup: &Path, leaf: bool, a: &[u64]) -> Vec<u64> {
    let name = if leaf { "lvm6-q-leaf.bin" } else { "lvm6-q.bin" };
    let (_, mut loaded) = qbin::decode(&std::fs::read(setup.join(name)).unwrap()).unwrap();
    let c = &mut loaded.c;
    if let Some(bus) = &loaded.minibus { assert_eq!((bus.seeds.len(), bus.reads.len()), (0,0)); }
    let aux = Aux { bits: &loaded.bits, bout: &loaded.bout, csum: &loaded.csum, ..Aux::default() };
    let mut scratch = vec![F64::ZERO; REC_BASE + (1 << 16)];
    let base = (29 + leaf as usize) << 15;
    let len = if leaf { 27072 } else { 19771 };
    for i in 0..len {
        scratch[REC_BASE+i] = F64(q[base+i]);
    }
    for i in 0..597 {
        scratch[REC_BASE+28672+i] = F64(q[(479 << 11)+i]);
    }
    for l in 0..17 {
        for j in 60..509 {
            // Copy zero aliases its unused second statement to the first.
            let at = if leaf && j >= 507 { 512 + j } else { j.min(507) };
            scratch[(1536+l)*1024+j] = F64(q[(992+l)*1024+at]);
        }
    }
    for l in 0..4 {
        let y = 4096*(96+l);
        let src = 4096*(125+l);
        for j in 60..509 {
            let r = 2752 - 60 + if leaf && j >= 507 { j + 1 } else { j.min(507) };
            scratch[y+1536+j] = F64(q[src+r]);
        }
        scratch[y + if leaf { 1589 } else { 1162 }] = F64(q[src+2751]);
    }
    let mut public = vec![0; 105];
    public[1] = 1;
    let stmt = if leaf {
        crate::keccak::leaf_stmt(header[64..96].try_into().unwrap(), 1 << 17)
    } else {
        header[32..64].try_into().unwrap()
    };
    for (i,w) in stmt.chunks_exact(8).chain(header[..32].chunks_exact(8)).enumerate() {
        public[7+i] = u64::from_le_bytes(w.try_into().unwrap());
    }
    if !leaf {
        // Find the 45 assertEq2s defining the terminal header's accumulator.
        // On the first pass only, bind each limb to the computed operand.
        // The second pass below checks the unmodified matrix with this header.
        let pub_base = c.regs_of(Src::Pub).next().unwrap().base;
        let mut binds = Vec::new();
        for (i,e) in c.ents.iter().enumerate() {
            if (pub_base+15..pub_base+105).contains(&(e.y as usize)) {
                let v = c.ents[i-2];
                assert_eq!((v.x,v.o,v.c), (e.x,2,e.c));
                assert!(v.y < (1 << 19) && e.o == 2);
                binds.push((i, e.y, v.y));
            }
        }
        assert_eq!(binds.len(), 90);
        for &(i,_,v) in &binds {
            c.ents[i].y = v;
        }
        let tmp = witness::witness_full(c, &loaded.pow, aux, &mut scratch, &public).unwrap();
        for &(_,y,v) in &binds {
            public[y as usize - pub_base] = tmp.z[v as usize].0;
        }
        drop(tmp);
        for (i,y,_) in binds {
            c.ents[i].y = y;
        }
    }
    let w = witness::witness_full(c, &loaded.pow, aux, &mut scratch, &public).unwrap();
    assert!(w.checked);
    eprintln!("{name} validated {} original matrix entries", c.ents.len());
    place(q, &w.z, leaf);
    // Compare the projection taken through the physical placement with the
    // original defining rows. Omitted inactive pages must contain zeros at
    // every referenced offset.
    let mut rebuilt = vec![F64::ZERO; 1 << 19];
    for &(src, dst, count) in if leaf { MOVES1 } else { MOVES0 } {
        for j in 0..64*count {
            rebuilt[64*src+j] = F64(q[64*dst+j]);
        }
    }
    for j in 0..1<<14 {
        let v = verifier::subdomain::contract(q[(127<<13)+j/2]) >> (32*(j%2));
        for k in 0..if leaf {12} else {11} {
            rebuilt[((16+k)<<14)+j] = F64((v >> (k + if leaf {11} else {0})) & 1);
        }
    }
    for e in &c.ents {
        if (e.y as usize) < rebuilt.len() {
            assert_eq!(rebuilt[e.y as usize], w.z[e.y as usize], "unplaced cell {}", e.y);
        }
    }
    let mut a = if leaf { a.to_vec() } else { public[15..].to_vec() };
    let pt: Vec<_> = a[..90].chunks_exact(2).map(|p| E::new(p[0],p[1])).collect();
    let value = c.phi_q_legacy(&pt[1..44]);
    if leaf {
        let previous = E::new(a[90], a[91]);
        assert_eq!((E::ONE + pt[0])*previous + pt[0]*value, pt[44]);
        eprintln!("checked the common 44-variable accumulator");
    } else {
        a.extend_from_slice(&value.to_limbs());
    }
    a
}

include!("moves.rs");

/// Pack only the referenced pages. Bit planes occupy consecutive bits of
/// a single subfield element. All remaining words retain the tower basis.
pub fn place(q: &mut [u64], z: &[F64], leaf: bool) {
    use verifier::subdomain::{contract, expand};
    for &(src, dst, count) in if leaf { MOVES1 } else { MOVES0 } {
        for j in 0..64*count {
            let at = 64*dst+j;
            assert_eq!(q[at], 0);
            q[at] = z[64*src+j].0;
        }
    }
    for k in 0..if leaf { 12 } else { 11 } {
        let bit = k + if leaf {11} else {0};
        for j in 0..1<<14 {
            let v = z[((16+k)<<14)+j].0;
            assert!(v <= 1);
            let at = (127<<13) + j/2;
            let col = bit + 32*(j%2);
            q[at] = expand(contract(q[at]) | (v << col));
        }
    }
}

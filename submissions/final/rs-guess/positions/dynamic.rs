//! Native evaluation of the public matrix template for the fixed 7/6 schedule.
use super::{Digest, F64};

pub struct Values {
    coeff: Vec<u64>,
    addresses: Vec<u64>,
}

impl Values {
    pub fn new(draws:&[Digest])->Self {
        assert_eq!(draws.len(),11);
        let mut coeff=Vec::with_capacity(11200);
        let mut addresses=Vec::with_capacity(1800);
        for digest in draws {
            for word in digest.chunks_exact(8) {
                coeff.push(u64::from_le_bytes(word.try_into().unwrap()));
            }
        }
        let constants:[(u64,u64);16]=include!("constants.in");
        for (base,h,n) in [(0,22,31),(7,20,20)] {
            let per=128/h;
            for i in 0..n {
                let d=&draws[base+i/per];
                let lo=u128::from_le_bytes(d[..16].try_into().unwrap());
                let x=(lo>>(i%per*h)) as u64 & ((1<<h)-1);
                coeff.push(x);
                for bit in (0..h-6).step_by(2) {
                    addresses.extend([4*((x>>bit)&3);4]);
                }
                let cap=x>>(h-6);
                addresses.extend([4*(cap%16)+73*(cap/16);4]);
                let mut w=F64(x);
                let ws=constants.map(|(c,d)| {
                    let result=w*F64(d);
                    w=w*(w+F64(c));
                    result
                });
                let mut basis=[F64(1);512];
                for j in 0..if base==0 {3} else {9} {
                    let half=1<<j;
                    for k in 0..half { basis[half+k]=basis[k]*ws[j]; }
                }
                if base==0 {
                    coeff.extend(ws[..15].iter().map(|a|1^a.0));
                    coeff.extend(basis[..7].iter().map(|&b|(ws[15]*b).0));
                } else {
                    coeff.extend(basis.iter().map(|b|b.0));
                    coeff.extend(basis[..6].iter().map(|&b|(ws[9]*b).0));
                }
            }
        }
        Self{coeff,addresses}
    }

    pub fn apply(&self, matrix:&mut [u8], plan:&[u8]) {
        assert_eq!(plan.len()%16,0);
        for p in plan.chunks_exact(16) {
            let offset=8*u32::from_le_bytes(p[..4].try_into().unwrap()) as usize;
            let source=u32::from_le_bytes(p[4..8].try_into().unwrap()) as usize;
            let v=if source<1<<31 {
                self.coeff[source]
            } else {
                u64::from_le_bytes(p[8..].try_into().unwrap())+
                    (self.addresses[source-(1<<31)]<<22)
            };
            matrix[offset..offset+8].copy_from_slice(&v.to_le_bytes());
        }
    }
}

impl Values {
    pub fn matrix(&self,name:&str)->super::typed::Matrix {
        let mut bytes=std::fs::read(format!("../../fixture0/{name}")).unwrap();
        let plan=std::fs::read(format!("../../{name}.plan")).unwrap();
        let start=std::time::Instant::now();
        self.apply(&mut bytes,&plan);
        eprintln!("{name} public coefficients {:?}",start.elapsed());
        super::typed::Matrix::decode(&bytes)
    }
}

// Development variant. The verifier constructs Opening from public challenges,
// transcript fields and the two public circuits only.
use super::{stack, typed};
use primitives::field::F128 as F;
use r3typed::{circuit::Circuit, qbin};
use std::path::Path;
const O:F = F::ONE;
const Z:F = F::ZERO;
const START:usize = 245799;
const SRC:usize = stack::PUB_Y + 15;
const WIDTHS:[usize;6] = [8,8,7,7,7,7];
const FIRST_ROW:usize = 1<<19;
pub type Point = [F;45];

fn get(z:&[u64], i:usize)->F { F::new(z[i],z[i+1]) }

// For each block, allocate the nonconstant nonsingleton subset products.
// Singleton addresses refer directly to the accumulator. Order by mask so
// the product with the least significant bit removed is always available.
fn walk(mut visit:impl FnMut(usize,usize,usize,usize)) {
    let (mut base, mut next) = (START, START+90);
    for width in WIDTHS {
        let mut addr=vec![0;1<<width];
        for mask in 1usize..1<<width {
            let bit=mask.trailing_zeros() as usize;
            let rest=mask & (mask-1);
            let x=base+2*bit;
            addr[mask]=if rest==0 {x} else {
                let p=next;
                next+=2;
                visit((p-START-90)/2,x,addr[rest],p);
                p
            };
        }
        base+=2*width;
    }
    assert_eq!(next,247837);
}

pub fn install(m:&mut typed::Matrix,w:&mut typed::Witness,q:&mut [u64],stmt:[u8;32])->Point {
    assert_eq!(include_bytes!("keep.bin").len()/4,START);
    assert_eq!(m.start[FIRST_ROW],m.terms.len());
    let values=w.public.split_off(15);
    assert_eq!(values.len(),90);
    assert_eq!(&w.z[SRC..SRC+90],&values);
    w.z[START..START+90].copy_from_slice(&values);
    w.z[SRC..SRC+90].fill(0);
    // Hide the leaf root and preceding statement in the same commitment.
    w.z[247837..247845].copy_from_slice(&w.public[3..11]);
    w.public[3..11].fill(0);
    for (j,p) in stmt.chunks_exact(8).enumerate() {
        w.public[3+j]=u64::from_le_bytes(p.try_into().unwrap());
    }
    w.z[SRC-12..SRC-4].copy_from_slice(&w.public[3..11]);
    for term in &mut m.terms {
        let i=term.y as usize;
        assert!(!(START..247845).contains(&i));
        if (SRC-12..SRC-4).contains(&i) { term.y=(247837+i-(SRC-12)) as u32; }
        if (SRC..SRC+90).contains(&i) { term.y=(START+i-SRC) as u32; }
    }
    walk(|row,x,y,dst| {
        let p=get(&w.z,x)*get(&w.z,y);
        w.z[dst..dst+2].copy_from_slice(&p.to_limbs());
        for (o,addr) in [x,y,dst].into_iter().enumerate() {
            for (j,c) in [O,F::Y].into_iter().enumerate() {
                m.terms.push(typed::Term{y:(addr+j) as u32,o:o as u8,c});
            }
        }
        m.start[FIRST_ROW+row+1]=m.terms.len();
    });
    m.start[FIRST_ROW+974..].fill(m.terms.len());
    stack::place(q,&w.z[..stack::WORDS]);
    let live=super::bridge::supported();
    for i in START..247845 {
        assert!(live[stack::moved(i).unwrap()/2]);
        assert_eq!(stack::view(q,&w.public,i), w.z[i]);
    }
    assert!(m.violations(&w.z).is_empty());
    std::array::from_fn(|i|get(&w.z,START+2*i))
}

pub fn circuits(setup:&Path)->[Circuit;2] {
    ["lvm6-q.bin","lvm6-q-leaf.bin"].map(|name| {
        qbin::decode(&std::fs::read(setup.join(name)).unwrap()).unwrap().1.c
    })
}
fn eq(a:&[F])->Vec<F> {
    let mut tab=vec![Z;1<<a.len()];
    tab[0]=O;
    for (j,&v) in a.iter().enumerate(){
        let h=1<<j;
        for i in 0..h {let x=v*tab[i];tab[i+h]=x;tab[i]+=x;}
    }
    tab
}
fn affine(weight:Option<F>,u:F)->[F;2] {
    match weight {
        Some(b)=>[b*(O+u),b+u],
        None=>[O+u,O]
    }
}
pub fn scale(weights:&[F])->F {
    weights.iter().fold(O,|s,&b|s*b*(O+b))
}

// Equality weights split as low[row % stride] * high[row / stride].
// The low table stays hot across rows. The longest suffix used to
// materialize 2^22 field elements before each pair of dot products.
fn weighted_pair(data: &[F], point: &[F]) -> [F; 2] {
    let (inner, outer) = point.split_at(point.len().min(10));
    let low = eq(inner);
    let dot = |row: &[F]| {
        let mut left = Z;
        let mut right = Z;
        for (&x, p) in low.iter().zip(row.chunks_exact(2)) {
            left += x * p[0];
            right += x * p[1];
        }
        [left, right]
    };
    if outer.is_empty() {
        return dot(data);
    }
    let high = eq(outer);
    let stride = 2 * low.len();
    assert_eq!(data.len(), stride * high.len());
    parallel::map_reduce(
        high.len(),
        || [Z; 2],
        |i| {
            let [l, r] = dot(&data[i * stride..(i + 1) * stride]);
            [high[i] * l, high[i] * r]
        },
        |[l, r], [x, y]| [l + x, r + y],
    )
}

// Stage one contracts the 21 private column coordinates. Stage two
// contracts the 23 already sampled row, output and selector coordinates.
pub struct Fold {
    data:Vec<F>, point:Vec<F>, weights:Vec<F>, index:usize,
    factor:F, delta:F, y:F, pub forms:Vec<[F;2]>,
}
impl Fold {
    pub fn new(q:&[Circuit;2],a:&Point,weights:&[F],previous:Option<(&Self,&[F])>)->Self {
        let first=previous.is_none();
        let other=eq(previous.map_or(&a[23..44],|(_,r)|r));
        let mut data=vec![Z;1<<if first {23} else {21}];
        for (k,circuit) in q.iter().enumerate() {
            for e in &circuit.ents {
                let i=k+2*(e.o as usize)+8*(e.x as usize);
                let j=e.y as usize;
                if first {data[i]+=e.c*other[j]} else {data[j]+=e.c*other[i]}
            }
        }
        let (factor,delta,forms)=previous.map_or((O,O,Vec::new()),|(p,_)|(p.factor,p.delta,p.forms.clone()));
        let point=if first {a[..23].to_vec()} else {a[23..44].to_vec()};
        assert_eq!(weights.len(),15);
        assert_ne!(scale(weights),Z);
        Self{data,point,weights:weights.to_vec(),index:0,factor,delta,y:a[44],forms}
    }
    pub fn message(&self)->[F;3] {
        let i=self.index;
        let [left,right]=weighted_pair(&self.data,&self.point[i+1..]);
        let rest=scale(self.weights.get(i+1..).unwrap_or_default());
        let w=self.weights.get(i).copied();
        let b=w.unwrap_or(O);
        let a=self.point[i];
        let l=b*(O+a);
        let d=w.map_or(O,|v|v+a);
        let t=self.delta*b*self.y;
        let slope=left+right;
        [rest*(self.factor*l*left+t),
         rest*(self.factor*(l*slope+d*left)+t),
         rest*self.factor*d*slope]
    }
    pub fn bind(&mut self,u:F) {
        let i=self.index;
        let [c,d]=affine(self.weights.get(i).copied(),u);
        self.forms.push([c,d]);
        self.factor*=c+d*self.point[i];
        self.delta*=c;
        for j in 0..self.data.len()/2 {
            let v=self.data[2*j];
            self.data[j]=v+u*(v+self.data[2*j+1]);
        }
        self.data.truncate(self.data.len()/2);
        self.index+=1;
    }
    pub fn end(&self)->F {
        assert_eq!(self.data.len(),1);
        self.factor*self.data[0]+self.delta*self.y
    }
    pub fn groups(&self,a:&Point)->[F;6] {
        assert_eq!(self.forms.len(),44);
        let mut i=0;
        WIDTHS.map(|width|{
            let mut p=O;
            for _ in 0..width {
                let [c,d]=self.forms[i];
                p*=c+d*a[i];i+=1;
            }
            p
        })
    }
}

// All inputs to this verifier reduction are public. The output is one
// affine claim against the same committed stack as the arithmetic gates.
pub struct Opening {
    pub end:F, pub groups:[F;6], pub r:Vec<F>, pub weights:[Vec<F>;2],
}
impl Opening {
    pub fn bind(&self,q:&[Circuit;2],rho:F,w:&mut [F],stmt:[u8;32])->F {
        assert_eq!(self.r.len(),44);
        let mut forms=Vec::new();
        for (u,b) in [(&self.r[..23],&self.weights[0]),(&self.r[23..],&self.weights[1])] {
            assert_eq!(b.len(),15);
            for (i,&v) in u.iter().enumerate(){forms.push(affine(b.get(i).copied(),v));}
        }
        let p0=q[0].phi_q_legacy(&self.r[1..]);
        let p1=q[1].phi_q_legacy(&self.r[1..]);
        let phi=p0+self.r[0]*(p0+p1);
        let mut delta=O;
        for &[c,_] in &forms {delta*=c;}
        let mut target=rho*(self.end+self.groups.iter().fold(phi,|p,&g|p*g));
        // Each K word is embedded into two GF(2^32) limbs.
        let mut add=|addr:usize,weight:F| {
            for (j,m) in [O,F::Y].into_iter().enumerate() {
                let i=2*stack::moved(addr+j).unwrap();
                w[i]+=weight*m;
                w[i+1]+=weight*m*F::new(2,0);
            }
        };
        add(START+88,rho*delta);
        let mut factor=rho;
        let mut base=0;
        let mut next=START+90;
        for (block,width) in WIDTHS.into_iter().enumerate() {
            factor*=rho;
            let mut poly=vec![O];
            for &[c,d] in &forms[base..base+width] {
                let n=poly.len();
                for i in 0..n {
                    poly.push(poly[i]*d);
                    poly[i]*=c;
                }
            }
            target+=factor*(self.groups[block]+poly[0]);
            for (mask,&v) in poly.iter().enumerate().skip(1) {
                let addr=if mask.is_power_of_two(){START+2*(base+mask.trailing_zeros() as usize)}
                    else {next+=2;next-2};
                add(addr,factor*v);
            }
            base+=width;
        }
        assert_eq!(next,247837);
        // The extra Keccak row computes the entire public statement.
        for (lane,p) in stmt.chunks_exact(8).enumerate() {
            factor*=rho;
            let i=2*stack::cell(5,lane,2501);
            w[i]+=factor;
            w[i+1]+=factor*F::new(2,0);
            target+=factor*F::new(u64::from_le_bytes(p.try_into().unwrap()),0);
        }
        target
    }
}

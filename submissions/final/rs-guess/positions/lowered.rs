//! Evaluate the initial weight after all twelve binary folds. Retired probes
//! and opened rows still follow the ordinary switch and high-tail equations.
use super::{bridge, sponge, E, LOW};
use primitives::{field::F128Unreduced as Wide, multilinear::eq_table};

pub struct Lanes<'a> {
    pub sp: &'a [sponge::Sponge<'a>;2],
    pub mu: E,
    pub scales: &'a [E;32],
    pub reference: Option<Vec<E>>,
}

fn sum_products(a: &[E], b: &[E]) -> E {
    assert_eq!(a.len(),b.len());
    a.iter().zip(b).fold(Wide::ZERO, |s,(&x,&y)| s ^ x.mul_unreduced(y)).reduce()
}

// Position i = 16*row + column. Each column has 194 tiles of 128 pairs.
// The twelfth column is only partially occupied. Padded weights are zero.
struct Projection {
    low: Vec<E>,
    pages: Vec<E>,
}
impl Projection {
    fn new(alpha: &[E], poly: &[E]) -> Self {
        assert_eq!((alpha.len(),poly.len(),LOW[0]),(12,97,24832));
        let cols = eq_table(&alpha[..4]);
        let low = eq_table(&alpha[4..11]);
        let top = eq_table(&alpha[11..]);
        let mut pages = Vec::with_capacity(12*194);
        for &col in &cols[..12] {
            for &v in poly {
                pages.extend([col*top[0]*v,col*top[1]*v]);
            }
        }
        Self {low,pages}
    }

    fn residual(&self, weights:&[E]) -> E {
        assert_eq!(weights.len(),16*LOW[0]);
        let mut total=Wide::ZERO;
        for (page,&factor) in self.pages.iter().enumerate() {
            let start=(page%194)*128*16+page/194;
            let mut s=Wide::ZERO;
            for (j,&v) in self.low.iter().enumerate() {
                s ^= v.mul_unreduced(weights[start+16*j]);
            }
            total ^= factor.mul_unreduced(s.reduce());
        }
        total.reduce()
    }
}

// One prepared triple per Keccak lane. A lane has ten pages, grouped
// 4 + 4 + 2. The two parity weights are common to all 150 lanes.
struct Triple([E;3]);
impl Triple {
    fn dot(&self, rhs:&Triple) -> E { sum_products(&self.0,&rhs.0) }
}

impl Lanes<'_> {
    pub fn evaluate(&self, alpha:&[E], poly:&[E], lambda:E, rest:&[E]) -> E {
        let proj=Projection::new(alpha,poly);
        let mut total=proj.residual(rest);
        let (_,mut dual)=bridge::tower();
        let mut low=proj.low;
        let mut pages=proj.pages;
        let mut power=E::ONE;
        for twist in 0..4 {
            let mut sum=E::ZERO;
            // Each successive k needs the preceding conjugate squared once.
            for (which,sp) in self.sp.iter().enumerate() {
                let mut point=sp.point.iter().map(|&x| sponge::frob(x,97)).collect::<Vec<_>>();
                let mut weights=sp.weights.iter().map(|&x| sponge::frob(x,97)).collect::<Vec<_>>();
                let mut mu=sponge::frob(self.mu,97);
                for k in (0..32).rev() {
                    let row=eq_table(&point[..8]);
                    let high=eq_table(&point[8..12]);
                    let seg=eq_table(&point[12..]);
                    let mut parity=[Wide::ZERO;2];
                    for (i,&v) in row.iter().enumerate() {
                        parity[i&1] ^= v.mul_unreduced(low[i/2]);
                    }
                    let halves:[E;2]=std::array::from_fn(|h|
                        dual[h]*parity[0].reduce()+dual[2+h]*parity[1].reduce());
                    let scales=Triple([high[0]+high[1]+high[2]+high[3],
                                       high[4]+high[5]+high[6]+high[7],
                                       high[8]+high[9]+high[10]+high[11]]);
                    let mut tile_values=[E::ZERO;150];
                    for (dst,tile) in tile_values.iter_mut().zip(pages.chunks_exact(10)) {
                        let group=Triple(std::array::from_fn(|g| {
                            let mut v=Wide::ZERO;
                            for j in 0..4.min(10-4*g) {
                                v ^= tile[4*g+j].mul_unreduced(high[j]+high[j+4]+high[j+8]+high[j+12]);
                            }
                            v.reduce()
                        }));
                        *dst=group.dot(&scales);
                    }
                    let skip=usize::from(which==0);
                    let mut lanes=Wide::ZERO;
                    for (l,bits) in weights.chunks_exact(64).enumerate() {
                        let mut v=Wide::ZERO;
                        for m in skip..6 {
                            v ^= seg[m].mul_unreduced(tile_values[(m-skip)*25+l]);
                        }
                        lanes ^= v.reduce().mul_unreduced(sum_products(&sponge::encode(bits),&halves));
                    }
                    sum+=lanes.reduce()*self.scales[k]*if which==0 {E::ONE} else {mu};
                    for v in point.iter_mut().chain(&mut weights) { *v=v.square(); }
                    mu=mu.square();
                }
            }
            total+=power*bridge::sigma(sum,(4-twist)%4);
            power*=lambda;
            for x in low.iter_mut().chain(&mut pages).chain(&mut dual) {
                *x=bridge::sigma(*x,1);
            }
        }
        total
    }
}

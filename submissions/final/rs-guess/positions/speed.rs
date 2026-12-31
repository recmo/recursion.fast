//! Native counterparts of the packed matrix and paired sparse Phi evaluators.
//! The coefficient and address on each term already include all public updates.
use super::{typed, E};
use primitives::{field::F128Unreduced as Wide, multilinear::eq_table};
use r3typed::circuit::{Circuit, Ent};

pub fn check() -> bool {
    std::env::var_os("CHECK_SPEED").is_some()
}

// 10/10/10/11 split. Within an x block group by selector and high y.
// Non-unit coefficients stay on the low product so they may vary per proof.
struct Tables {
    a: Vec<E>, b: Vec<E>, c: Vec<E>, d: Vec<E>, g: [E; 4],
}
impl Tables {
    fn new(x: &[E], y: &[E], g: [E;4]) -> Self {
        assert_eq!((x.len(), y.len()), (20, 21));
        Self { a:eq_table(&x[..10]), b:eq_table(&x[10..]),
               c:eq_table(&y[..10]), d:eq_table(&y[10..]), g }
    }

    fn evaluate(&self, terms: impl Iterator<Item=(usize,usize,usize,E)>) -> E {
        let mut buckets = vec![Wide::ZERO; 4*2048];
        let mut used = vec![false; buckets.len()];
        let mut keys = Vec::new();
        let mut total = Wide::ZERO;
        let mut high = 0;
        let mut flush = |block: usize, keys: &mut Vec<usize>, used: &mut [bool], buckets: &mut [Wide]| {
            let mut s = [Wide::ZERO; 4];
            for index in keys.drain(..) {
                let v = std::mem::replace(&mut buckets[index], Wide::ZERO);
                used[index] = false;
                s[index >> 11] ^= self.d[index & 2047].mul_unreduced(v.reduce());
            }
            let mut dot = Wide::ZERO;
            for (g,v) in self.g.iter().zip(s) { dot ^= g.mul_unreduced(v.reduce()); }
            total ^= self.b[block].mul_unreduced(dot.reduce());
        };
        for (x,y,o,c) in terms {
            if x >> 10 != high {
                flush(high, &mut keys, &mut used, &mut buckets);
                high = x >> 10;
            }
            let key = (o << 11) + (y >> 10);
            if !used[key] { keys.push(key); used[key] = true; }
            let a = self.a[x & 1023];
            let v = if c == E::ONE { a } else { a*c };
            buckets[key] ^= v.mul_unreduced(self.c[y & 1023]);
        }
        flush(high, &mut keys, &mut used, &mut buckets);
        total.reduce()
    }
}

pub fn matrix(m: &typed::Matrix, x: &[E], y: &[E], gamma: E) -> E {
    let g = [E::ONE, gamma, gamma.square(), gamma.square()];
    let t = Tables::new(x,y,g);
    let value = t.evaluate(m.start.windows(2).enumerate().flat_map(|(i, r)|
        m.terms[r[0]..r[1]].iter().map(move |e| (i,e.y as usize,e.o as usize,e.c))));
    if check() {
        let (a,b) = (eq_table(x),eq_table(y));
        let mut old = E::ZERO;
        for (i,u) in a.into_iter().enumerate() {
            for e in m.row(i) {old += u*g[e.o as usize]*e.c*b[e.y as usize];}
        }
        assert_eq!(value,old,"SpeedMatrix");
    }
    value
}

// Both circuits are evaluated at the same point. Use one set of tables,
// share identical prefix and suffix runs, and gather only the distinct middle.
pub fn paired(q: &[Circuit;2], p: &[E]) -> [E;2] {
    let t = Tables::new(&p[2..22], &p[22..], eq_table(&p[..2]).try_into().unwrap());
    let eval = |es: &[Ent]| t.evaluate(es.iter().map(|e|
        (e.x as usize,e.y as usize,e.o as usize,e.c)));
    let (a,b) = (&q[0].ents[..], &q[1].ents[..]);
    let start = a.iter().zip(b).take_while(|(x,y)| x==y).count();
    let end = a[start..].iter().rev().zip(b[start..].iter().rev()).take_while(|(x,y)| x==y).count();
    let shared = eval(&a[..start]) + eval(&a[a.len()-end..]);
    let pair = [a,b].map(|es| shared + eval(&es[start..es.len()-end]));
    if check() {
        assert_eq!(pair, q.each_ref().map(|c| c.phi_q_legacy(p)), "SparsePhi");
    }
    pair
}

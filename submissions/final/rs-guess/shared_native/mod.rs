// Adapted from zkfriendly, recursion.fast PR 1183 at ad8a6853 (Apache-2.0).
// Native Rust transcript and compact substituted witness.
use primitives::field::F128 as F;
mod arithmetic;
mod sponge;
use arithmetic::{Product, eq, shift};
use sponge::{Claim, Layer};
type Poly = [F; 5];
const Z: F = F::ZERO;
const O: F = F::ONE;

fn at(p: &[F], t: F) -> F {
    p.iter().rev().fold(Z, |a, &x| a * t + x)
}
fn mix(a: F, b: F, t: F) -> F {
    a + t * (a + b)
}

pub struct Gates {
    pub a: Vec<F>,
    pub b: Vec<F>,
    pub c: Vec<F>,
}
pub struct Wires {
    pub matrix: Vec<F>,
    pub witness: Vec<F>,
}
pub struct Endpoint {
    pub value: F,
    pub point: Vec<F>,
    pub weights: Vec<F>,
}
pub struct Output {
    pub bottom: Endpoint,
    pub top: Endpoint,
    pub ry: Vec<F>,
    pub full: F,
    pub bits: F,
    pub shifted: Vec<F>,
    pub m_eval: F,
    pub rx: Vec<F>,
    pub gamma: F,
}
pub type State = [u64; 25];

// The caller supplies the input to each four-round segment in index order.
// At each active row the next segment starts at the preceding output.
// The commitment and final reduction are outside this module.
trait Rounds {
    fn draw(&mut self, price: usize) -> Result<F, &'static str>;
    fn squeeze(&mut self) -> F;
    fn write(&mut self, fields: &[F]);
}
fn prove_with(
    t: &mut impl Rounds,
    layer_for: impl Fn(usize, &Claim) -> Layer,
    gates: Gates,
    wire: impl FnOnce(&[F], F) -> Wires,
    bit_eval: impl FnOnce(&[F]) -> F,
) -> Result<Output, &'static str> {
    let mut r = vec![t.draw(6)?];
    for _ in 0..26 {
        r.push(t.squeeze());
    }
    let mut tau = r[..15].to_vec();
    for _ in 0..5 {
        tau.push(t.draw(1)?);
    }
    let alpha = t.draw(1)?;
    if alpha == Z {
        return Err("zero gate mix");
    }
    let mut gate = Product::gates(gates, &tau)?;
    let mut claim = Claim::first(&r);
    let mut rx = Vec::new();
    let mut abc = [Z; 3];
    let mut top = None;
    let mut gamma = Z;
    let mut eta = Z;
    let mut wire = Some(wire);
    let mut wired = None;
    let mut ry = Vec::new();
    let mut shifted = Vec::new();
    let mut full = Z;
    let mut m_eval = Z;
    for stage in 0..3 {
        let mut layer = layer_for(stage, &claim);
        let mut value = claim.value + claim.iota(stage + 1);
        if stage == 1 {
            gamma = t.draw(2)?;
            eta = t.draw(1)?;
            let s = claim.point.iter().fold(O, |acc, &a| acc * a * (O + a));
            if s == Z || eta == Z {
                return Err("zero wire scale");
            }
            let wires = wire.take().unwrap()(&rx, gamma);
            value += eta * s * (abc[0] + gamma * (abc[1] + gamma * abc[2]));
            wired = Some(Product::wire(wires, &claim.point)?);
        }
        let mut point = Vec::new();
        for j in 0..24 {
            let mode = claim.point.get(j).copied();
            let degree = 2 + usize::from(stage == 0) + usize::from(j >= 15);
            let mut p = layer.message(&claim.point, j);
            let part = match (stage, j) {
                (0, 0..20) => Some((&mut gate, alpha)),
                (1, 0..21) => Some((wired.as_mut().unwrap(), eta)),
                _ => None,
            };
            if let Some((prod, k)) = &part {
                let poly = prod.message();
                for i in 0..5 {
                    p[i] += *k * poly[i];
                }
            }
            if p[degree + 1..].iter().any(|&v| v != Z) {
                return Err("excess degree");
            }
            let end = at(&p, O);
            let expected = match mode {
                Some(a) => mix(p[0], end, a),
                None => p[0] + end,
            };
            if expected != value {
                return Err("inconsistent round");
            }
            if mode.is_some() {
                t.write(&p[1..=degree]);
            } else {
                t.write(&[p[0]]);
                t.write(&p[2..=degree]);
            }
            let u = t.draw(if degree == 4 { 3 } else { 2 })?;
            value = at(&p, u);
            layer.bind(j, u);
            point.push(u);
            if let Some((prod, _)) = part {
                prod.bind(u);
            }
            if stage == 0 && j == 19 {
                rx = point.clone();
                abc = gate.values();
                t.write(&abc);
                value += alpha * gate.prefix * (abc[0] * abc[1] + abc[2]);
            }
            if stage == 1 && j == 20 {
                ry = point.clone();
                let (d, q) = shift(&claim.point, &ry)?;
                shifted = q;
                let [m, z, _] = wired.as_ref().unwrap().values();
                full = z;
                m_eval = m * d.inv();
                t.write(&[z]);
                value += eta * m * z;
            }
        }
        let (f, b) = layer.tail(value)?;
        t.write(&f[1..]);
        if stage == 0 {
            t.write(&b);
        }
        let beta = t.draw(3)?;
        claim = Claim::next(&point, beta, at(&f, beta));
        if stage == 0 {
            top = Some(claim.endpoint(at(&b, beta) + claim.output_iota(), true));
        }
    }
    let bits = bit_eval(&ry);
    t.write(&[bits]);
    Ok(Output {
        bottom: claim.endpoint(claim.value, false),
        top: top.unwrap(),
        ry,
        full,
        bits,
        shifted,
        m_eval,
        rx,
        gamma,
    })
}

use super::{stack, typed, typed_sum, ProverState, F64};

impl Rounds for ProverState {
    fn draw(&mut self, price: usize) -> Result<F, &'static str> {
        Ok(F::from_limbs(self.chain().unwrap().ground_t(1u64 << (64-price))))
    }
    fn squeeze(&mut self) -> F {
        F::from_limbs(self.chain().unwrap().draw())
    }
    fn write(&mut self, fields: &[F]) {
        self.add_scalars(fields);
    }
}

pub(super) fn reduce(ps: &mut ProverState, inputs: &[State], q: &[u64],
                     matrix: &typed::Matrix, witness: &typed::Witness, low: &[u64])
                     -> ([Endpoint; 2], typed_sum::Claim) {
    let mut segments = vec![[0;25]; 32768];
    for m in 0..6 {
        for r in 0..stack::ACTIVE {
            segments[4096*m+r] = if m == 0 { inputs[r] } else { stack::state(q,m-1,r) };
        }
    }
    let mut abc = [();3].map(|_| vec![Z; 1<<20]);
    for x in 0..1<<20 {
        for t in matrix.row(x) {
            abc[(t.o as usize).min(2)][x] += t.c.mul_base(F64(witness.z[t.y as usize]));
        }
    }
    let [a,b,c] = abc;
    let out = prove_with(ps, |stage, claim| Layer::new(stage,&segments,claim),
        Gates { a,b,c }, |rx,gamma| {
            let g = [O, gamma, gamma.square(), gamma.square()];
            let mut m = vec![Z;1<<21];
            for (x,r) in eq(rx).into_iter().enumerate() {
                for t in matrix.row(x) {
                    m[t.y as usize] += r * g[t.o as usize] * t.c;
                }
            }
            Wires { matrix:m, witness:witness.z.iter().map(|&v| F::new(v,0)).collect() }
        }, |ry| super::sponge::plane(low,ry)).expect("shared reduction");
    let private = (out.full + out.bits + super::sponge::typed_public(&witness.public,&out.ry)
        + super::sponge::typed_padding(&out.ry)) * F::new(3,0).inv();
    ([out.bottom,out.top],typed_sum::Claim { ry: out.ry, scale:O, private, plane:out.bits })
}

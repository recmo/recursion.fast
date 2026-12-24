#![allow(dead_code)]
mod format;
mod keccak;
mod rows;
mod sponge;
mod stack;
mod typed;
mod typed_sum;
use primitives::{field::F128 as E, transcript::ProverState};
use std::{
    fs::{read, write},
    path::Path,
};
use typed::{Matrix, Term, Witness};
use typed_sum::Rows;

struct Fixture {
    empty: bool,
}
impl Rows for Fixture {
    fn row(&self, x: usize) -> &[Term] {
        const ROW: [Term; 3] = [
            Term {
                y: 0,
                o: 0,
                c: E::ONE,
            },
            Term {
                y: 1,
                o: 1,
                c: E::ONE,
            },
            Term {
                y: 2,
                o: 3,
                c: E::ONE,
            },
        ];
        if !self.empty && [0, 321650, 1048575].contains(&x) {
            &ROW
        } else {
            &[]
        }
    }
}

fn test(m: &impl Rows, w: Witness, q: &[u64], out: &Path, expect_empty: bool) {
    let low = stack::embed(q);
    let public: Vec<_> = w.public.iter().flat_map(|x| x.to_le_bytes()).collect();
    let oracle = fs6::oracle::get();
    let mut ps = ProverState::v6(fs6::Transcript::start(oracle, &public).forbid(vec![16, 69, 261]));
    let claim = typed_sum::reduce(&mut ps, m, &w, &low);
    if expect_empty {
        assert_eq!(claim.scale, E::ZERO);
        assert_eq!(claim.private, E::ZERO);
    }
    assert_eq!(
        claim.private,
        claim.scale * sponge::dot(&sponge::typed_weights(&claim.ry), &low)
    );
    assert_eq!(claim.plane, sponge::plane(&low, &claim.ry));
    // The test oracle uses the full virtual vector, independently of
    // both the prover's folding order and the physical transpose.
    let eq = primitives::multilinear::eq_table(&claim.ry);
    let z = sponge::dot(&eq, &w.z);
    let plane = sponge::dot(
        &eq[32 * stack::PAGE..45 * stack::PAGE],
        &w.z[32 * stack::PAGE..45 * stack::PAGE],
    );
    assert_eq!(claim.plane, plane);
    let check: Vec<_> = [z.c0, z.c1, plane.c0, plane.c1]
        .into_iter()
        .flat_map(u64::to_le_bytes)
        .collect();
    write(out.join("typed-sum.check"), check).unwrap();
    // Only the standalone test binds the final plane at this point.
    ps.chain().unwrap().bind();
    let (body, tr) = ps.into_v6();
    assert_eq!((body.len(), tr.len()), (1872, 65));
    let mut bytes = Vec::new();
    for (query, ans) in tr {
        assert_eq!(oracle.ask(&query), ans);
        bytes.extend_from_slice(&(query.len() as u64).to_le_bytes());
        bytes.extend_from_slice(&query);
        bytes.extend_from_slice(&ans);
    }
    write(out.join("typed-sum.bin"), body).unwrap();
    write(out.join("typed-sum.trace"), bytes).unwrap();
    println!("typed sumcheck 1872 bytes, 62 draws, private and bit claims checked");
}

fn main() {
    parallel::set_num_threads(1);
    fs6::oracle::install(Box::new(fs6::oracle::Local::keyed(&[7; 32])));
    let args: Vec<_> = std::env::args_os().collect();
    let out = Path::new(&args[1]);
    let mut q = vec![0; stack::WORDS];
    if args[2] == "--fixture" || args[2] == "--empty" {
        let public: Vec<_> = (0..105).collect();
        let mut y = vec![0; stack::WORDS];
        y[..3].copy_from_slice(&[5, 7, 27]);
        y[(32 << 14) + 19] = 1;
        y[(44 << 14) + 81] = 1;
        stack::place(&mut q, &y);
        let z = (0..1 << 21).map(|i| stack::view(&q, &public, i)).collect();
        let empty = args[2] == "--empty";
        test(&Fixture { empty }, Witness { public, z }, &q, out, empty);
    } else {
        let m = Matrix::decode(&read(&args[2]).unwrap());
        let signed = format::from_file(&read(&args[3]).unwrap()).unwrap();
        let vk = signed.pi[72..104].try_into().unwrap();
        let f = keccak::node_stmt(
            signed.pi[8..40].try_into().unwrap(),
            signed.pi[40..72].try_into().unwrap(),
        );
        stack::write(&mut q, &signed, vk, f);
        let w = m.build(&mut q, &signed.pi).unwrap();
        test(&m, w, &q, out, false);
    }
}

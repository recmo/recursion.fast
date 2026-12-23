use super::*;
use layout::{COUNT, PAGE};

pub fn check(
    oracle: &'static dyn Oracle,
    packet: &format::Signed,
    vk: Digest,
    statement: Digest,
    matrix: &[u8],
) {
    assert!(format::sig_ok(
        &vk,
        &format::trace_digest(&packet.tr),
        &packet.sig
    ));
    let mut q = vec![0; stack::WORDS];
    let _inputs = stack::write(&mut q, packet, vk, statement);
    let matrix = typed::Matrix::decode(matrix);
    let witness = matrix.build(&mut q, &packet.pi).expect("typed witness");
    let m = layout::map();
    let inv = layout::inverse(&m);
    let mut used = [false; COUNT];
    for term in &matrix.terms {
        if let Some(i) = stack::moved(term.y as usize) {
            used[i / PAGE] = true;
        }
    }
    assert_eq!(used.iter().filter(|&&b| b).count(), 84);
    println!(
        "{} typed matrix entries checked, 84 physical non-bit pages",
        matrix.terms.len()
    );
    drop(matrix);
    let s = layout::apply(&m, &q);
    let old = layout::apply(&inv, &s);
    assert_eq!(q, old);
    for y in 0..=stack::ONE_Y {
        assert_eq!(witness.z[y], stack::view(&old, &witness.public, y));
    }
    drop(witness);
    for p in 0..COUNT {
        let active = p * PAGE < 6 * 25 * stack::ROWS
            || used[p]
            || (stack::STREAM / PAGE..=(stack::SIG + 596) / PAGE).contains(&p)
            || (stack::X / PAGE..=(stack::X + 17 * 512 - 1) / PAGE).contains(&p)
            || p >= stack::BIT / PAGE;
        assert_eq!(active, layout::packed(p) < 192, "page {p}");
        assert_eq!(!active, m[p] % 64 >= 48);
        if !active {
            assert!(
                q[p * PAGE..(p + 1) * PAGE].iter().all(|&x| x == 0),
                "inactive page {p}"
            );
        }
    }
    println!(
        "256-page permutation, 192 live pages, {} words round trip",
        q.len()
    );
    let _guard = verifier::subdomain::enter(true);
    let raw = stack::embed(&q);
    let low = layout::apply(&m, &raw);
    assert_eq!(low, stack::embed(&s));
    // Include nonzero weights on every page, even the empty ones.
    let ry: Vec<_> = (1..=21).map(|i| E::new(i * 587, i * 415)).collect();
    let mut weights = sponge::typed_weights(&ry);
    for (i, w) in weights.iter_mut().enumerate() {
        *w += E::new(i as u64, 89);
    }
    let target = sponge::dot(&weights, &raw);
    assert_eq!(target, sponge::dot(&layout::apply(&m, &weights), &low));
    drop(weights);
    let f = bridge::pack_native(&low);
    for r in f.chunks_exact(16) {
        assert!(r[12..].iter().all(|&x| x == E::ZERO));
    }
    println!(
        "{} bridge coefficients, 4 trailing zero columns in all {} rows",
        f.len(),
        f.len() / 16
    );
    tree::check_sparse(oracle, &f);
}

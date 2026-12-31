"""Install the verifier-only optimizations in a generated recovered crate."""
from pathlib import Path
import shutil
import sys


def install(crate):
    root = Path(crate) / "src/terminal"
    for file in ("speed.rs", "lowered.rs"):
        shutil.copyfile(Path(__file__).with_name(file), root / file)

    def change(file, old, new):
        path = root / (file + ".rs")
        body = path.read_text()
        if body.count(old) != 1:
            raise ValueError(f"{path}: expected exactly one {old!r}")
        path.write_text(body.replace(old, new))

    change("mod", "mod dynamic;", "mod dynamic;\nmod speed;\nmod lowered;")
    file = "shared_native/mod"
    src = (root / (file + ".rs")).read_text()
    start = src.index("let y=eq(&q);")
    change(file, src[start:src.index("full=rd.word()?;", start)],
           "let m=super::speed::matrix(matrix,&rx,&q,gamma);\n                ")
    sig = "pub fn bind(&self,q:&[Circuit;2],rho:F,w:&mut [F],stmt:[u8;32])->F {"
    change("acc", sig, sig + """
        self.bind_mode::<false>(q,rho,w,stmt)
    }
    """ + sig.replace("bind(", "bind_mode<const FAST:bool>("))
    change("acc", """let p0=q[0].phi_q_legacy(&self.r[1..]);
        let p1=q[1].phi_q_legacy(&self.r[1..]);""", """let [p0,p1]=if FAST {
            super::speed::paired(q,&self.r[1..])
        } else {
            q.each_ref().map(|c| c.phi_q_legacy(&self.r[1..]))
        };""")
    for file, names in [("bridge_shared", ("sigma", "tower")), ("sponge", ("frob", "encode"))]:
        for name in names:
            change(file, f"fn {name}(", f"pub(super) fn {name}(")
    for name in ("sponge", "conjugate"):
        change("sponge", f"fn {name}(", f"fn {name}<const LOWER:bool>(")
    for i in range(2):
        change("sponge", f"sponge(emit, &sp[{i}]", f"sponge::<LOWER>(emit, &sp[{i}]")
    loop = """for (row, &v) in r[..ROWS].iter().enumerate() {
                add(emit, cell(seg_idx, l, row), v, col);
            }"""
    change("sponge", loop, "if !LOWER { " + loop + " }")
    change("sponge", "        conjugate(\n", "        conjugate::<false>(\n")
    change("sponge", "conjugate(&mut |", "conjugate::<LOWER>(&mut |")
    change("sponge", "pub fn batch(", """pub fn batch(w:&mut[E],sp:&[Sponge;2],ry:&[E],mu:E,scales:&[E;32]){
    batch_mode::<false>(w,sp,ry,mu,scales)
}
pub fn batch_mode<const LOWER:bool>(""")
    change("mod", "target,None).expect", "target,None,None).expect")
    change("mod", """sponge::batch(&mut w,&sp,&row.ry,mu,&scales);
    let circuits=acc::circuits(setup);
    let extra=endpoint.bind(&circuits,rho,&mut w,statement);
    read_opening(rd,(root,samples),&w,row.private+value+extra,Some(tag))?;""",
           """let circuits=acc::circuits(setup);
    let extra=endpoint.bind_mode::<true>(&circuits,rho,&mut w,statement);
    let reference=if speed::check() {
        let mut all=w.clone();
        sponge::batch(&mut all,&sp,&row.ry,mu,&scales);
        Some(all)
    } else {None};
    sponge::batch_mode::<true>(&mut w,&sp,&row.ry,mu,&scales);
    let lanes=lowered::Lanes{sp:&sp,mu,scales:&scales,reference};
    read_opening(rd,(root,samples),&w,row.private+value+extra,Some(tag),Some(lanes))?;""")
    change("opening", "tag:Option<Digest>,", "tag:Option<Digest>,\n    lanes:Option<lowered::Lanes<'_>>,")
    change("opening", 'let mut projected = std::env::var_os("CHECK_PROJECTION").map(|path| (path, w.clone()));',
           """let path = std::env::var_os("CHECK_PROJECTION");
    let mut projected = match lanes.as_ref().and_then(|l| l.reference.as_ref()) {
        Some(full) => Some(bridge::verify_batch(full, target, answers, lambda).0),
        None if lanes.is_none() && path.is_some() => Some(w.clone()),
        _ => None,
    };
    // Only switch/probe contributions need dense folding. The initial weights
    // have no high tail and can be evaluated once at the final polynomial.
    let rest = if lanes.is_some() { std::mem::take(&mut w) } else { Vec::new() };
    let mut alphas = Vec::with_capacity(12);""")
    change("opening", "if let Some((_, values)) = &mut projected {",
           """alphas.extend(fold.challenges.iter().map(|&(x,_)|x));
        if let Some(values) = &mut projected {""")
    change("opening", """if let Some((path, values)) = projected {
                assert_eq!(values.len(), LOW[i]);""",
           """let correction = lanes.as_ref().map_or(E::ZERO, |lanes|
                lanes.evaluate(&alphas, &high[..LOW[i]], lambda, &rest));
            let dense = projected.map(|values| dot(&values, &high[..LOW[i]]));
            if lanes.is_some() && let Some(v) = dense {
                assert_eq!(correction, v, "SpeedLanes4 + LoweredProjection");
                eprintln!("checked matrix, paired Phi and projection");
            }
            if let Some(path) = path {
                let initial = dense.unwrap_or(correction);""")
    change("opening", "dot(&values, &high[..LOW[i]]).to_limbs()", "initial.to_limbs()")
    change("opening", "dot(&fold.weight, &high) == fold.claim", "dot(&fold.weight, &high) + correction == fold.claim")
    (root.parent / "main.rs").touch()


if __name__ == "__main__":
    install(sys.argv[1])

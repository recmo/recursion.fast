"""Make a local differential reader for a staged AVX2 14/11/9 Rust project."""
import os
from pathlib import Path
import shutil
import subprocess
import sys

project, scratch, packet_dir, setup, stem = [Path(p).resolve() for p in sys.argv[1:]]
if not scratch.exists():
    scratch.mkdir(parents=True)
    for name in ("Cargo.toml", "Cargo.lock"):
        shutil.copyfile(project / name, scratch / name)
    shutil.copytree(project / "src", scratch / "src")
    path = scratch / "src/terminal/shared_native/mod.rs"
    text = path.read_text()
    marker = "let m=super::speed::matrix(matrix,&rx,&q,gamma);"
    if text.count(marker) != 1:
        raise RuntimeError("expected the 14/11/9 native matrix call")
    path.write_text(text.replace(marker, marker + """
                if let Some(path)=std::env::var_os("CHECK_MATRIX76") {
                    let mut data=Vec::new();
                    for v in [gamma,m].iter().chain(rx.iter()).chain(q.iter()) {
                        super::codec::put_e(&mut data,v.to_limbs());
                    }
                    std::fs::write(path,data).unwrap();
                }"""))
elif not (scratch / "src/terminal/shared_native/mod.rs").is_file():
    raise RuntimeError("use a new scratch directory or a prior diagnostic build")
# Independently batch the typed, sponge and plane contributions so every
# partial Lean evaluation can be checked against the same signed transcript.
def instrument(name, marker, replacement):
    source = scratch / "src/terminal" / name
    before = source.read_text()
    if replacement in before:
        return
    if before.count(marker) != 1:
        raise RuntimeError(f"unrecognized diagnostic source {source}")
    source.write_text(before.replace(marker, replacement))

instrument("mod.rs", "let extra=endpoint.bind_mode::<true>", """
    let mut residual76=vec![E::ZERO;w.len()];
    sponge::batch(&mut residual76,&sp,&row.ry,mu,&scales);
    let mut plane76=vec![E::ZERO;w.len()];
    let cut76=2*stack::BIT;
    plane76[cut76..].swap_with_slice(&mut residual76[cut76..]);
    RESIDUAL76.set([w.clone(),residual76,plane76]).ok().unwrap();
    let extra=endpoint.bind_mode::<true>""")
instrument("opening.rs", "fn read_opening(", """static RESIDUAL76: std::sync::OnceLock<[Vec<E>;3]> = std::sync::OnceLock::new();
fn read_opening(""")
instrument("opening.rs", "let initial = dense.unwrap_or(correction);", """
                let mut buf=Vec::new();
                for weights76 in RESIDUAL76.get().unwrap() {
                let mut residual=bridge::verify_batch(weights76,target,answers,lambda).0;
                for &alpha in &alphas {
                    for j in 0..residual.len()/2 {
                        let x=residual[2*j];
                        residual[j]=x+alpha*(x+residual[2*j+1]);
                    }
                    residual.truncate(residual.len()/2);
                }
                codec::put_e(&mut buf,dot(&residual,&high[..LOW[i]]).to_limbs());
                }
                std::fs::write(std::env::var_os("CHECK_RESIDUAL76").unwrap(),buf).unwrap();
                let initial = dense.unwrap_or(correction);""")
if "avx2" not in Path("/proc/cpuinfo").read_text().lower():
    raise RuntimeError("the local AVX2 diagnostic requires AVX2")
env = dict(os.environ, RUSTFLAGS="-C target-cpu=native", CARGO_PROFILE_RELEASE_LTO="false",
           CARGO_TARGET_DIR=str(scratch / "target"), CHECK_SPEED="1",
           CHECK_MATRIX76=str(stem)+"mat", CHECK_PROJECTION=str(stem)+"eq",
           CHECK_RESIDUAL76=str(stem)+"rest", RF_SETUP=str(setup))
subprocess.run(["cargo", "build", "--release", "--offline", "--locked", "-j1"],
               cwd=scratch, env=env, check=True)
subprocess.run([scratch / "target/release/unified_final", "verify"], cwd=packet_dir,
               env=env, check=True)
Path(str(stem)+"vk").write_bytes(bytes.fromhex((packet_dir/"vk.hex").read_text()))
for suffix, size in (("vk", 32), ("eq", 32), ("mat", 688), ("rest", 48)):
    if Path(str(stem)+suffix).stat().st_size != size:
        raise RuntimeError(f"unexpected {suffix} size")

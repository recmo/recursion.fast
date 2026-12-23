"""Stage the pinned tree kernel and the three-segment Keccak reduction.

The older sponge kernel repeats two real segments to pad six to eight.
The unified verifier pads three to four with a *zero* Keccak state and
zero round constant. That dummy contributes no endpoint weight.
"""
from pathlib import Path
import shutil
import sys


def replace(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"unrecognized GKR source near {old!r}")
    return text.replace(old, new)


def stage(crates, dest):
    crates = crates.resolve()
    src = crates / "keccak_gkr" / "src"
    if (dest / "src").resolve() == src:
        raise ValueError("the staged crate must be separate from the pinned source")
    shutil.copytree(src, dest / "src", dirs_exist_ok=True)
    deps = []
    for name in ("parallel", "primitives", "pcs", "fiat_shamir_prover", "verifier", "tracing"):
        pkg = name if name in ("fiat_shamir_prover", "verifier", "tracing") else "experimental_" + name
        alias = "fiat_shamir" if name == "fiat_shamir_prover" else name
        deps.append(f'{alias} = {{ package = "{pkg}", path = "{crates / name}" }}')
    (dest / "Cargo.toml").write_text('''[package]
name = "experimental_keccak_gkr"
version = "0.1.0"
edition = "2024"
[features]
every = []
p17 = []
bench = []
[dependencies]
''' + "\n".join(deps) + "\n")
    file = dest / "src" / "unpacked.rs"
    s = replace(file.read_text(), "shape.round(sponge_segment(shape, m), step)",
                "if shape.depth() == 8 && m == 3 { 0 } else { shape.round(sponge_segment(shape, m), step) }")
    s = replace(s, "let rc = RC[rounds[m] - 1];",
                "let rc = if rounds[m] == 0 { 0 } else { RC[rounds[m] - 1] };")
    s = replace(s, "live[sponge_segment(shape, m)] += weight;",
                "if shape.depth() != 8 || m < 3 { live[sponge_segment(shape, m)] += weight; }")
    s = replace(s, "ps.grind(fiat_shamir::grinding_bits((shape.seg_log() + lane_vars) as u128));",
                "ps.grind(if shape.depth() == 8 { 4 } else { fiat_shamir::grinding_bits((shape.seg_log() + lane_vars) as u128) });")
    file.write_text(s)
    file = dest / "src" / "witness.rs"
    s = replace(file.read_text(), "        if !self.is_derived(round, g) {", """
        // Round numbers are 1..=24. Index zero denotes the zero padded segment.
        if self.shape.depth() == 8 && round == 0 {
            static ZERO: [u64; BLOCK_LEN] = [0; BLOCK_LEN];
            return &ZERO;
        }
        if !self.is_derived(round, g) {""")
    file.write_text(s)


if __name__ == "__main__":
    stage(*(Path(arg) for arg in sys.argv[1:]))

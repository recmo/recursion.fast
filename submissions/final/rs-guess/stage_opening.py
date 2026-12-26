"""Stage the short terminal opening against the submission's pinned CRT kernel."""
import argparse
from pathlib import Path
import re
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
final = here.parent
packed = final / "packed674"
terminal = packed / "unified/terminal"
fast = terminal / "fast11"


def edit(path, *changes):
    text = path.read_text()
    for before, after in changes:
        if text.count(before) != 1:
            raise ValueError(f"{path}: expected one occurrence of {before!r}")
        text = text.replace(before, after)
    path.write_text(text)


def prepare_kernel(kernel):
    kernel.mkdir(parents=True)
    pin = "3d5149fbee10d5ccc9f4071c217c8fde5c576aea"
    with subprocess.Popen(["git", "archive", pin, "submissions/final/prover-src"],
                          cwd=final.parents[1], stdout=subprocess.PIPE) as archive:
        subprocess.run(["tar", "--strip-components=3", "-x", "-C", kernel],
                       stdin=archive.stdout, check=True)
        if archive.wait():
            raise RuntimeError("git archive failed")
    core = Path("crates/r3core/src/open6.rs")
    shutil.copyfile(final / "prover-src" / core, kernel / core)
    test = core.with_name("short_folds.rs")
    shutil.copyfile(final / "prover-src" / test, kernel / test)
    shutil.copyfile(final / "lean/ColumnTiles.lean", kernel / core.with_name("ColumnTiles.lean"))
    edit(kernel / test, ("../../../../lean/ColumnTiles.lean", "ColumnTiles.lean"))
    subprocess.run([sys.executable, "-B", packed / "stage_kernel.py", kernel], check=True)
    edit(kernel / "crates/r3core/Cargo.toml",
         ("[dependencies]", "[dependencies]\nkeccak256.workspace = true"))


def stage(out, baseline):
    kernel = out / "kernel"
    prepare_kernel(kernel)
    subprocess.run([sys.executable, "-B", terminal / "compact_l0/bench/stage.py",
                    kernel / "crates", out / "bench"], check=True)
    src = out / "bench/src"
    shutil.copyfile(here / "opening14.rs", src / "main.rs")
    shutil.copyfile(packed / "opening.rs", src / "opening.rs")
    shutil.copyfile(packed / "bridge_shared.rs", src / "bridge_shared.rs")
    shutil.copyfile(fast / "compact_wire.rs", src / "compact_wire.rs")
    shutil.copyfile(fast / "wire.rs", src / "wire.rs")
    shutil.copyfile(fast / "signed.rs", src / "signed.rs")
    shutil.copyfile(terminal.parent / "sparse/layout.rs", src / "layout.rs")
    pages = (fast / "placement.rs").read_text().split("pub fn pages()")[1].split("pub fn project")[0]
    (src / "placement.rs").write_text("use super::layout;\npub fn pages()" + pages)
    if baseline:
        edit(src / "main.rs", ("[24832, 1552, 97]", "[32768, 2048, 128]"))
    install(src, baseline)


def install(src, baseline=False):
    """Apply the same opening to the synthetic driver or the full terminal."""
    shutil.copyfile(here / "bridge14.rs", src / "bridge.rs")
    if not baseline:
        edit(src / "profile.rs", ("5 * 16", "2 * 16"),
             ("        17,\n        267698353477,", "        16,\n        267764471396,"))
        edit(src / "wire.rs", ("2_944", "2_448"))
        edit(src / "compact_wire.rs", ("L2 + 2936", "L2 + 2440"))
    edit(src / "opening.rs",
         ("b::prove_folds(tr, l,", "b::prove_folds_at(tr, l, LOW[i],"),
         ("else { 1 << l.log_k }", "else { LOW[i] }"),
         ("rd.rounds(l, w,", "rd.rounds_at(l, LOW[i], w,"),
         ("if i == 2 { 128 }", "if i == 2 { LOW[i] }"),
         ("values.len(), 128", "values.len(), LOW[i]"), ("high[..128]", "high[..LOW[i]]"),
         ("b::switch_claim(\n            l,\n            folded", "b::switch_claim_at(\n            l, LOW[i],\n            folded"),
         ("b::switch_claim(\n            l,\n            fold.", "b::switch_claim_at(\n            l, LOW[i],\n            fold."),
         ("        let mut next = None;\n        samples = vec![];\n        if i < 2 {\n            next = Some(cap",
          "        if high[len-4..].iter().all(|v| *v == E::ZERO) { return None; }\n        let mut next = None;\n        samples = vec![];\n        if i < 2 {\n            next = Some(cap"))
    # Keep packed storage and opened-row evaluation short. Only the CRT
    # input vectors need to reach a power of two.
    edit(src / "tree_shared.rs",
         ("assert_eq!(f.len(), 16 * k);", "assert_eq!(f.len(), 16 * LOW[i]);"),
         ("            f.chunks_exact(16)", "            let mut col = Vec::with_capacity(k);\n"
          "            col.extend(f.chunks_exact(16)"),
         ("                .collect()\n        })\n        .collect();",
          "            );\n            col.resize(k, F64::ZERO);\n            col\n"
          "        })\n        .collect();"))
    table = (final / "lean/ColumnTiles.lean").read_text().split("def blocks : List Block := [")[1].split("]")[0]
    blocks = [tuple(map(int, row)) for row in re.findall(r"⟨(\d+), (\d+), (\d+)⟩", table)]
    assert len(blocks) == 18
    (src / "blocks.rs").write_text(repr(blocks))
    # Explicitly zero unsupported slots even for dense public weights.
    p = src / "bridge_shared.rs"
    text = p.read_text()
    start = "parallel::map_collect(1 << 19, |i| {"
    for value in ["E::ZERO"] * 3 + ["[E::ZERO; 4]", "E::ZERO"]:
        if start not in text:
            raise ValueError("unexpected bridge layout")
        text = text.replace(start, "parallel::map_collect(16 * LOW[0], |i| {\n"
                            "        if padding(i) { return " + value + "; }", 1)
    if start in text:
        raise ValueError("unexpected bridge loop")
    p.write_text(text)


def install_terminal(src):
    """Upgrade a freshly staged fast11 terminal. The original source stays intact."""
    install(src)
    edit(src / "mod.rs",
         ("17/11/9", "16/11/9"),
         ("mod bridge;", "mod bridge;\nconst LOW: [usize; 3] = [24832, 1552, 97];"))
    edit(src / "placement.rs",
         ("assert_eq!(super::wire::FIXED - super::compact_wire::SAVE, 18840);",
          "assert_eq!(super::wire::FIXED - super::compact_wire::SAVE, 18936);\n"
          "    super::bridge::supported();"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--baseline", action="store_true")
    parser.add_argument("--kernel", action="store_true", help="prepare just the kernel")
    parser.add_argument("--terminal", action="store_true",
                        help="upgrade a fresh, already staged fast11 terminal in place")
    args = parser.parse_args()
    if args.kernel:
        prepare_kernel(args.out.resolve())
    elif args.terminal:
        if args.baseline:
            parser.error("leave the staged terminal unchanged for the baseline")
        install_terminal(args.out.resolve())
    else:
        stage(args.out.resolve(), args.baseline)

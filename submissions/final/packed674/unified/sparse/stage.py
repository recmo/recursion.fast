"""Produce an experimental offline sparse native prover in its own directory."""
from pathlib import Path
import os
import shutil
import sys

here = Path(__file__).resolve().parent
terminal = here.parent / "terminal"
sys.path.insert(0, str(terminal))
from stage_open import stage


def edit(path, replacements):
    text = path.read_text()
    for before, after in replacements:
        assert text.count(before) == 1, (path, before)
        text = text.replace(before, after)
    path.write_text(text)


def stage_terminal(crates, dest):
    mode = os.environ.get("UNIFIED_SEARCH", "window")
    if mode not in ("first", "window"):
        raise ValueError(f"unknown UNIFIED_SEARCH={mode!r}")
    # Zero optional draws enters the existing deterministic fallback immediately.
    budget = "0, 0, 0" if mode == "first" else "900_000_000, 400_000_000, 1_200_000_000"
    stage(crates, dest)
    shutil.copyfile(here / "layout.rs", dest / "layout.rs")
    shutil.copyfile(here / "holes.rs", dest / "compact_wire.rs")
    edit(dest / "tree.rs", [
        ("pub fn choose(o: &dyn Oracle, i: usize, state: Digest)",
         "pub fn choose(o: &dyn Oracle, i: usize, state: Digest, prior: usize)"),
        ("        offset += len;", """        offset += len;
        if best.as_ref().is_some_and(|x| compact_wire::fits(i, prior, x.0)) {
            break;
        }"""),
    ])
    edit(dest / "mod.rs", [
        ("tree::choose(o, i, tr.state())",
         "tree::choose(o, i, tr.state(), path_sizes[..i].iter().sum())"),
        ("mod bridge;", "mod bridge; mod layout; mod compact_wire;"),
        ("16_000_000, 5_000_000, 6_000_000", budget),
        ("18,\n        1241277175149", "17,\n        20807050464"),
        ("13,\n        19231137994910", "12,\n        54181661054"),
        ("let bound = bind(&mut tr, commit(oracle, &low));", """
    let pages = layout::map();
    let sparse = layout::apply(&pages, &low);
    assert_eq!(low,layout::apply(&layout::inverse(&pages), &sparse));
    let bound = bind(&mut tr, commit(oracle, &sparse));"""),
        ("let opening = tr.body_len();", """
    let w = layout::apply(&pages, &w);
    assert_eq!(sponge::dot(&w,&sparse),target);
    let opening = tr.body_len();"""),
        ("let capture = signed::Capture", """
    let transport = compact_wire::encode(&pi).unwrap();
    let expanded = compact_wire::decode(&transport).unwrap();
    assert_eq!(expanded,pi);
    eprintln!("logical {} sparse {} paths {:?}",pi.len(),transport.len(),sizes);
    let pi = expanded;
    let capture = signed::Capture"""),
        ("(pi, capture.1.into_inner().unwrap())", "(transport, capture.1.into_inner().unwrap())"),
    ])
    edit(dest / "wire.rs", [
        ("21_736", "21_224"),
        ("7_424 + 18 * 256, 13_064 + 13 * 256, 19_336", "7_424 + 17 * 256, 12_808 + 12 * 256, 18_824"),
    ])
    with (dest / "mod.rs").open("a") as f:
        f.write("pub fn restore_wire(pi:&[u8])->Option<Vec<u8>>{compact_wire::decode(pi)}\n")


def build(crates, out, staged=None):
    src = out / "src"
    if staged is None:
        stage_terminal(crates, src / "terminal")
    else:
        # Use the same terminal Rust sources as the native build, with a
        # separate local oracle for the outer proof and the original signed J.
        shutil.copytree(staged, src / "terminal", ignore=shutil.ignore_patterns("matrix.bin"))
    for name in ("format.rs", "keccak.rs"):
        shutil.copyfile(crates / "r3core/examples/packed674" / name, src / name)
    sys.path.insert(0, str(here.parent))
    from layout import UNIFIED
    (src / "lengths.txt").write_text("".join(f"{n}\n" for n in UNIFIED.wire()[1]))
    shutil.copyfile(here.parent / "rows.rs", src / "rows.rs")
    shutil.copyfile(terminal / "open_check.rs", src / "main.rs")
    edit(src / "main.rs", [
        ("&[7; 32]", """&{
            let mut key = [7u8; 32];
            if let Some(label) = args.get(4) {
                let hex = label.to_str().unwrap();
                assert_eq!(hex.len(), 64);
                for (i,b) in key.iter_mut().enumerate() {
                    *b = u8::from_str_radix(&hex[2*i..2*i+2],16).unwrap();
                }
            }
            key
        }"""),
        ("write(out.join(\"terminal.bin\"), pi).unwrap();", """
    let logical = terminal::restore_wire(&pi).unwrap();
    write(out.join("terminal.bin"), logical).unwrap();
    write(out.join("inplace.bin"), pi).unwrap();"""),
    ])


if __name__ == "__main__":
    if sys.argv[1] == "--terminal-only":
        stage_terminal(*(Path(x).resolve() for x in sys.argv[2:]))
    else:
        build(*(Path(x).resolve() for x in sys.argv[1:]))

"""Instrument a scratch copy of compact42 terminal sources for run.sh."""

from pathlib import Path
import shutil
import sys
from stage import edit


def stage(src, dest, aligned=False):
    shutil.copytree(src, dest, ignore=shutil.ignore_patterns("matrix.bin"))
    shutil.copyfile(Path(__file__).with_name("eliminate.rs"), dest / "eliminate.rs")
    edit(
        dest / "mod.rs",
        [
            ("mod layout;", "mod layout; mod eliminate;"),
            (
                "let low = stack::embed(&q);",
                """drop(matrix);
    let data = std::env::var_os("REDUCED_MATRIX").unwrap();
    let (matrix,witness) = eliminate::transform(std::path::Path::new(&data),&mut q,witness);
    let low = stack::embed(&q);""",
            ),
        ],
    )
    if "assert_eq!(n, 2104722);" in (dest / "typed.rs").read_text():
        edit(dest / "typed.rs", [("assert_eq!(n, 2104722);", "assert!(matches!(n,2104722 | 1988475));")])
    else:
        edit(dest / "eliminate.rs", [('Matrix::decode(&get("matrix.raw"))',
                                     'Matrix::decode_terms(&get("matrix.raw"), 1988475)')])
    edit(
        dest / "layout.rs",
        [
            (
                "(p & 0x0f) | ((p & 0xc0) >> 2) | ((p & 0x30) << 2)",
                "(p & 3) | ((p >> 4) << 2) | ((p & 12) << 4)",
            ),
            (
                "pub fn packed(p: usize) -> usize {",
                """pub fn packed(p: usize) -> usize {
    match original(p) {
        164..180 => original(p)+12,
        180..192 => original(p)-16,
        k => k,
    }
}
fn original(p: usize) -> usize {""",
            ),
        ],
    )
    if not aligned:
        edit(
            dest / "layout.rs",
            [("164..180", "157..180"), ("original(p)-16", "original(p)-23")],
        )
    path = dest / "compact_wire.rs"
    text = path.read_text()
    assert text.count("at + 64") == 2
    path.write_text(
        text.replace("7616;", "7600;")
        .replace("1208;", "1480;")
        .replace("21439 - prior", "21711 - prior")
        .replace("21440 - prior", "21712 - prior")
        .replace("at + 64", "at + 80")
        .replace("off + 64", "off + 80")
        .replace("64-byte zero suffix", "80-byte zero suffix")
    )


if __name__ == "__main__":
    if sys.argv[3:] not in ([], ["--aligned"]):
        raise SystemExit("usage: eliminate_stage.py SRC DEST [--aligned]")
    stage(Path(sys.argv[1]), Path(sys.argv[2]), bool(sys.argv[3:]))

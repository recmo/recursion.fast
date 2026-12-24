"""Use fs6's parallel minimum search for first-eligible terminal openings."""
from pathlib import Path
import sys


def stage(root):
    assert "const BUDGET: [usize; 3] = [0, 0, 0];" in (root/"mod.rs").read_text()
    wire = root/"compact_wire.rs"
    text = wire.read_text()
    assert "const NONCES:" in text
    wire.write_text(text.replace("const NONCES:", "pub(super) const NONCES:", 1))
    path = root/"tree.rs"
    text = path.read_text()
    start = text.index("    let mut hashes = vec!", text.index("pub fn choose("))
    end = text.index("    (nonce, pos, last)\n}", start)
    path.write_text(text[:start] + """    let (nonce, h, asked) = fs6::transcript::least_nonce_t(o, &state, LEVELS[i].query_t);
    assert!(nonce < 1u64 << compact_wire::NONCES[[7, 14, 20][i]].1);
    let (pos, last) = positions(o, i, h);
    let size = path(i, &pos).into_iter().map(|u| width(i, u)).sum::<usize>();
    eprintln!("L{i} first nonce {nonce}, {asked} queries, {size} sibling bytes");
""" + text[end:])


if __name__ == "__main__":
    stage(Path(sys.argv[1]))

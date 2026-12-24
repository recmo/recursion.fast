"""Parallelize the instance sumchecks in the generated terminal sponge prover."""
from pathlib import Path
import sys


def once(source, old, new):
    if source.count(old) != 1:
        raise ValueError(f"expected exactly one sponge fragment starting with {old[:64]!r}")
    return source.replace(old, new)


def rewrite(source):
    source = once(source, """            let mut v = Vec::with_capacity(N / 16 * U);
            for i in 0..N / 16 {
                for u in 0..U {
                    v.push(self.row(i, u, &eq));
                }
            }""", """            let mut v = vec![ZERO; N / 16 * U];
            parallel::chunks_mut(&mut v, U, |i, rows| {
                for (u, row) in rows.iter_mut().enumerate() {
                    *row = self.row(i, u, &eq);
                }
            });""")
    source = once(source, """        let mut h = ZERO;
        for (j, &s) in tail.iter().enumerate() {
            let mut inner = ZERO;""", """        // Each instance pair contributes independently. Addition in E
        // is XOR, so worker scheduling cannot change the transcript.
        let h = parallel::fold_reduce(tail.len(), || ZERO, |h, j| {
            let s = tail[j];
            let mut inner = ZERO;""")
    return once(source, """                h[k] += s * inner[k];
            }
        }
        point.push(round(""", """                h[k] += s * inner[k];
            }
        }, |x, y| from_fn(|k| x[k] + y[k]));
        point.push(round(""")


if __name__ == "__main__":
    src, = sys.argv[1:]
    path = Path(src) / "terminal" / "sponge_gkr.rs"
    path.write_text(rewrite(path.read_text()))

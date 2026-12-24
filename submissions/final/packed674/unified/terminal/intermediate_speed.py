"""Pipeline the unified commitment's row hashes and parallelize the leaf witness.

Run on the generated src directory before compiling the final driver. The
oracle decides whether to queue a batch or complete it on the current thread.
Both paths fill the same indexed rows before the first parent is computed.
"""
from pathlib import Path
import sys


def once(text, before, after):
    if text.count(before) != 1:
        raise ValueError(f"expected exactly one occurrence of {before[:60]!r}")
    return text.replace(before, after)


def pipeline(text):
    text = once(text, "use std::sync::Mutex;", """// The destination allocation is declared before the guard, hence outlives
// the flush on both normal return and unwind. Deferred::encode joins the
// producers before the guard is dropped.
struct DrainRows<'a>(&'a dyn Oracle);
impl Drop for DrainRows<'_> {
    fn drop(&mut self) {
        self.0.flush_rows();
    }
}""")
    text = once(text, "        let leaves = Mutex::new(vec![[0; 32]; 1 << height]);", """        let count = 1usize << height;
        let mut leaves = vec![[0u8; 32]; count];
        let drain = DrainRows(o);
        let dst = parallel::SendPtr(leaves.as_mut_ptr());""")
    start = text.index("                let mut hashes = vec!")
    stop = text.index("            },\n        );", start)
    text = text[:start] + """                let k = block.len() / width;
                assert!(first <= count && k <= count - first);
                let bytes = primitives::cast_slice(block);
                let stride = width * 8;
                // SAFETY: the deep NTT pass delivers each row once. Its
                // disjoint ranges index a fixed allocation that remains
                // untouched until drain has joined all pending writes.
                // The service copies its input into owned request buffers.
                let queued = unsafe {
                    o.submit_rows(dst.add(first), k, bytes, stride, 0, stride)
                };
                if !queued {
                    // SAFETY: a declined batch has no outstanding writes.
                    let out = unsafe { dst.slice(first, k) };
                    o.ask_rows_here(out, bytes, stride, 0, stride);
                }
""" + text[stop:]
    return once(text, "        let mut levels = vec![leaves.into_inner().unwrap()];",
                "        drop(drain);\n        let mut levels = vec![leaves];")


def parallel_tree(text):
    start = text.index("        digests[N + i] = keccak::leaf_item(")
    stop = text.index("    for i in 0..N {", start)
    return text[:start] + """    }
    const CHUNK: usize = 1024;
    parallel::chunks_mut(&mut digests[N..], CHUNK, |c, chunk| {
        let start = 32 * c * CHUNK;
        for (d, b) in chunk.iter_mut().zip(xs[start..].chunks_exact(32)) {
            *d = keccak::leaf_item(b.try_into().unwrap());
        }
    });
    for depth in (0..N.ilog2()).rev() {
        let first = 1usize << depth;
        let (before, children) = digests.split_at_mut(2 * first);
        parallel::chunks_mut(&mut before[first..], CHUNK, |c, chunk| {
            for (j, d) in chunk.iter_mut().enumerate() {
                let i = 2 * (c * CHUNK + j);
                *d = keccak::data_node(&children[i], &children[i + 1]);
            }
        });
    }
""" + text[stop:]


def stage(src):
    shared, witness = src / 'shared.rs', src / 'witness.rs'
    changes = {shared: pipeline(shared.read_text()), witness: parallel_tree(witness.read_text())}
    for path, content in changes.items():
        path.write_text(content)


if __name__ == '__main__':
    stage(Path(sys.argv[1]))

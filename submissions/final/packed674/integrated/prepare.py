"""Generate a standalone Rust object from the hash-pinned #901 source tree."""
from pathlib import Path
import sys
src = Path(sys.argv[1])
p = Path(__file__).resolve().parent
r = src/'crates/r3core/examples/packed674'
s=(p.parent/'main.rs').read_text()
s=s[:s.index('fn main()')]+'mod entry;\nfn main() {}\n'
(r/'main.rs').write_text('#![allow(dead_code)]\n'+s)
s=(p.parent/'native.rs').read_text()
(r/'native.rs').write_text('use super::*;\n'+s[s.index('fn eq_table('):s.index('fn weights(')].replace('fn eq_table(', 'pub(super) fn eq_table('))
(r/'entry.rs').write_bytes((p/'entry.rs').read_bytes())
# The original #674 service pool remains alive when the packed opening runs.
# Match its socket limit and leave room for both signing clients.
f=r/'service.rs'
s=f.read_text()
s=s.replace('pub const MAX_CONNS: usize = 29;', 'pub const MAX_CONNS: usize = 12;')
s=s.replace('wide_width: wide_width.clamp(1, 28)', 'wide_width: wide_width.clamp(1, 8)')
assert 'pub const MAX_CONNS: usize = 12;' in s and 'wide_width: wide_width.clamp(1, 8)' in s
f.write_text(s)
f=src/'crates/fs6/src/transcript.rs'
s=f.read_text()
if 'fn packed_seed_bytes(' not in s:
    s+='''\nimpl Transcript<'_> {
    pub fn packed_seed_bytes(&self) -> [u8;96] { self.buf.as_slice().try_into().unwrap() }
    pub fn packed_header_state(&self) -> Digest { self.trace[1].1 }
    pub fn packed_trace(&self) -> Trace { self.trace.clone() }
}\n'''
    f.write_text(s)

# Avoid inlining the 64-round software fallback into every portable field operation.
f=src/'crates/primitives/src/field/gf2_64.rs'
s=f.read_text()
if 'fn portable_product(' not in s:
    assert '        software::clmul(a, b)' in s
    s=s.replace('        software::clmul(a, b)', '        portable_product(a, b)', 1)
    s+='''
#[cfg(all(target_arch = "x86_64", not(target_feature = "pclmulqdq")))]
#[inline(never)]
fn portable_product(a: u64,b: u64) -> u128 {
    if std::is_x86_feature_detected!("pclmulqdq") {
        return unsafe { x86_64::clmul(a,b) };
    }
    software::clmul(a,b)
}
'''
    f.write_text(s)

"""Stage the packed CRT kernel and expose the replay reader in a fresh source tree."""
import argparse
import shutil
from pathlib import Path


def stage(src, monomial):
    here = Path(__file__).resolve().parent
    # The pinned encoder has only a scalar fallback for short leaves.
    lanes = Path('crates/keccak256/src/lanes.rs')
    shutil.copyfile(here.parent / 'prover-src' / lanes, src / lanes)
    core = src / 'crates/r3core'
    path = core / 'src/open6.rs'
    manifest = core / 'Cargo.toml'
    # The release archive predates the optional terminal basis. Overlay only
    # the matching r3core file, preserving the archived intermediate kernels.
    if monomial:
        source = (here.parent / 'prover-src/crates/r3core/src/open6.rs').read_text()
        if path.read_text().split('pub mod balanced {')[0] != source.split('pub mod balanced {')[0]:
            raise ValueError('unexpected recursive kernel in release archive')
    else:
        # The pinned fold kernel always uses the novel basis. Never allow
        # switching just the CRT encoder with a later Cargo invocation.
        source = path.read_text() + """
#[cfg(feature = "monomial")]
compile_error!("Restage with PACKED674_MONOMIAL=1 to switch both folds and CRT");
"""
    start = source.index('pub mod balanced {')
    a = source.index('pub mod crt {', start)
    b = source.index('/// Flatten the physical B stack', a)
    source = source[:a] + (here / 'crt.rs').read_text() + '\n' + source[b:]
    a = source.index('mod reader {', start)
    b = source.index('pub fn replay_node(', a)
    path.write_text(source[:a] + 'pub ' + source[a:b].replace('pub(super)', 'pub') + source[b:])
    features = 'monomial = ["p17"]\n'
    if monomial:
        features += 'default = ["monomial"]\n'
    manifest.write_text(manifest.read_text().replace('[features]\n', '[features]\n' + features))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('src', type=Path)
    parser.add_argument('--monomial', action='store_true')
    args = parser.parse_args()
    stage(args.src, args.monomial)

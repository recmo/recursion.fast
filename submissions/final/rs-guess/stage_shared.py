"""Install shared rounds into a fresh experimental 14-column terminal source tree."""
from pathlib import Path
import argparse
import shutil
from stage_opening import edit


def stage(dest):
    here = Path(__file__).resolve().parent
    shutil.copytree(here/'shared_native', dest/'shared_native')
    shutil.copyfile(here/'shared_codec.rs', dest/'front.rs')
    with (dest/'front.rs').open('a') as f:
        f.write('\npub const PACKED: usize = SIZE;\n')
    edit(dest/'front.rs', ('const LOGICAL:', 'pub const LOGICAL:'))
    edit(dest/'wire.rs', ('.expect("front nonce overflow");', '.expect("front nonce overflow").to_vec();'))
    driver = dest/'mod.rs'
    text = driver.read_text()
    fixture = text[text.index('pub fn front_fixture'):text.index('pub fn prove(')]
    edit(driver,
        ('mod sponge_gkr;', 'mod shared_native;'),
        (fixture, ''),
        ('let claims = sponge_gkr::prove(&mut ps, &inputs, &q);',
         'let (claims, row) = shared_native::reduce(&mut ps, &inputs, &q, &matrix, &witness, &low);'),
        ('"Sponge reduction {:?}"', '"Shared reduction {:?}"'),
        ('    let row = typed_sum::reduce(&mut ps, &matrix, &witness, &low);\n', ''),
        ('197 + batch::QUERIES', '143 + batch::QUERIES'),
        ('debug_assert_eq!(sponge::dot(&w, &low), target);','assert_eq!(sponge::dot(&w, &low), target);'),
        ('debug_assert_eq!(sponge::dot(&w, &low), row.private);','assert_eq!(sponge::dot(&w, &low), row.private);'))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('terminal', type=Path)
    parser.add_argument('--fixture', action='store_true', help='use a local signed intermediate')
    args = parser.parse_args()
    stage(args.terminal)
    if args.fixture:
        main = args.terminal.parent/'main.rs'
        head, sep, body = main.read_text().partition('fn main() {')
        if not sep or 'terminal::prove' not in body:
            raise ValueError('unexpected driver')
        main.write_text(head + Path(__file__).with_name('shared_fixture.rs').read_text())

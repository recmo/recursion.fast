"""Stage fused local CRT hashing and a bounded secure-service pipeline."""
from pathlib import Path
import sys


def stage(src):
    path = src / 'terminal/tree.rs'
    code = path.read_text()
    before = code.index('    // Keep eight workers busy', code.index('pub fn build('))
    after = code.index('    Tree { nodes, prep, points: pts }', before)
    replacement = Path(__file__).with_name('crt_speed.rs').read_text()
    assert code[before:after].count('prep.blocks8(') == 1
    path.write_text(code[:before] + replacement + code[after:])


if __name__ == '__main__':
    stage(Path(sys.argv[1]))

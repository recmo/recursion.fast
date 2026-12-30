"""Stage the scored 14-column entry with 15/12/9 draws in a fresh directory."""

import argparse
from contextlib import chdir, redirect_stdout
import json
from pathlib import Path
import re
import shutil
import tempfile

import joint_cert
import stage_merkle

HERE = Path(__file__).resolve().parent
FINAL = HERE.parent


def split_last_layer(modules, stops=(0, 19, 25)):
    """Bound peak memory by compiling the largest region in batches."""
    path = modules / 'ShortLayer2.lean'
    text = path.read_text()
    namespace = f'{joint_cert.NS}.Guess.ShortLayer2'
    start = text.index('namespace ' + namespace)
    header = text[start:text.index('def test', start)] + 'namespace R2\n'
    footer = f'end R2\nend\nend {namespace}\n'
    for i, stop in enumerate(stops):
        cut = text.index(f'def band{stop} :', text.index('namespace R2'))
        name = f'ShortLayer2Part{i}'
        (modules / f'{name}.lean').write_text(text[:cut] + footer)
        text = f'import {name}\n\n' + header + text[cut:]
    path.write_text(text)


def package(lean):
    lean.mkdir()
    for src in (FINAL / 'lean').glob('*.lean'):
        shutil.copyfile(src, lean / src.name)
    stage_merkle.stage(lean)
    with tempfile.TemporaryDirectory() as tmp:
        modules = Path(tmp)
        covers = json.loads((HERE / 'joint_covers.json').read_text())
        for i, cover in enumerate(covers):
            with chdir(HERE), (modules / f'ShortLayer{i}.lean').open('w') as f, redirect_stdout(f):
                joint_cert.emit(cover)
        split_last_layer(modules)
        joint_cert.adaptive(modules)
        for name in ('Recover9', 'TrialReader', 'JointPrice', 'JointDraw', 'TagLog', 'JointMachine'):
            shutil.copyfile(HERE / f'{name}.lean', modules / f'{name}.lean')
        for src in modules.glob('*.lean'):
            with (lean / src.name).open('x') as out:
                out.write(re.sub(r'^#print axioms .*\n', '', src.read_text(), flags=re.M))
    solution = lean / 'Solution.lean'
    text = solution.read_text()
    for old, new in [
        ('import TerminalWiring', 'import JointCertified'),
        ('Packed674.Unified.submission Packed674.Unified.Emit.terminal',
         'Packed674.Columns14.TrialEntry.submission'),
        ('Packed674.Unified.Emit.certificate_of_wiring Packed674.Unified.Terminal.wiring',
         'Packed674.Columns14.TrialEntry.certified'),
    ]:
        if text.count(old) != 1:
            raise ValueError(f'unexpected Solution template for {old}')
        text = text.replace(old, new)
    solution.write_text(text)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('destination', type=Path)
    parser.add_argument('--graded', action='store_true')
    args = parser.parse_args()
    package(args.destination)
    if args.graded:
        from grades import stage_lean
        stage_lean(args.destination)

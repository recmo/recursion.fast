"""Stage the graded shared entry in a new Lean module directory."""
from pathlib import Path
import re
import argparse
import shutil
import tempfile

import grades
import joint_cert
import package_joint
import shared_accept
import shared_chain
import shared_draw
import shared_entry
import shared_events
import shared_history
import shared_pipeline
import shared_policy
import shared_replay
import shared_rows
import shared_trail


HERE = Path(__file__).resolve().parent


def generate(deps, out):
    for src in [HERE / 'BitLabels.lean', *HERE.glob('Shared*.lean')]:
        if src.name != 'SharedFixture.lean':
            (out / src.name).write_text(src.read_text())
    (out / 'SharedChain.lean').write_text(shared_chain.generate())
    (out / 'SharedAcceptance.lean').write_text(shared_accept.generate(False))
    (out / 'SharedHistory.lean').write_text(shared_history.generate(deps))
    replay = shared_replay.generate(deps).replace('import JointLate', 'import SharedLate')
    (out / 'SharedReplay.lean').write_text(replay)
    for generator in (shared_draw, shared_pipeline, shared_entry, shared_policy,
                      shared_trail, shared_events, shared_rows):
        generator.stage(deps, out)


def package(lean, bits=False):
    lean.mkdir()
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp) / 'base'
        package_joint.package(base)
        grades.stage_lean(base)
        deps = Path(tmp) / 'templates'
        deps.mkdir()
        joint_cert.adaptive(deps)
        replaced = {src.stem for src in deps.glob('Joint*.lean')} - {'JointBinding'}
        replaced.update(('JointMachine', 'TagLog'))
        generate(deps, base)
        if bits:
            import bit_stage
            changes = Path(tmp) / 'bits'
            bit_stage.stage(base, changes)
            for path in changes.glob('*.lean'):
                shutil.copyfile(path, base / path.name)
            shutil.copyfile(HERE / 'BitWire.lean', base / 'BitWire.lean')
        for src in base.glob('*.lean'):
            if src.stem in replaced:
                continue
            text = src.read_text()
            if src.stem == 'Solution':
                if bits:
                    text = 'import BitWire\n' + text
                for old, new in [('import JointCertified', 'import SharedCertified'),
                                 ('Columns14.TrialEntry.', 'Columns14.SharedEntry.')]:
                    if old not in text:
                        raise ValueError(f'expected {old} in Solution')
                    text = text.replace(old, new)
            for mod in re.findall(r'^import (\w+)', text, flags=re.M):
                if mod in replaced:
                    raise ValueError(f'{src.name} still imports {mod}')
            with (lean / src.name).open('x') as out:
                out.write(re.sub(r'^#print axioms .*\n?', '', text, flags=re.M))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lean', type=Path)
    parser.add_argument('--bits', action='store_true')
    package(**vars(parser.parse_args()))

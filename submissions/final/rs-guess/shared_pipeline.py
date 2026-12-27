"""Generate the actual graded extractor pipeline with shared challenge loads."""
from pathlib import Path
import sys


def generate(deps):
    text = (deps / 'JointPipeline.lean').read_text()
    text = text.replace('import JointMachine', 'import SharedChain')
    text = text.replace('import JointScan', 'import SharedScan')
    text = text.replace('JointChain.stage', 'SharedChain.stage')
    for old,new in [('471234','469844'), ('1031969','1030579')]:
        if text.count(old) != 1:
            raise ValueError(f'unexpected trial pipeline size template {old}')
        text = text.replace(old,new)
    return text


def stage(deps, out):
    (out / 'SharedPipeline.lean').write_text(generate(deps))
    for module in ('Path', 'Layer', 'Carry', 'Run'):
        src = (deps / f'Joint{module}.lean').read_text()
        if module == 'Path':
            # SharedReplay already contains the row relation and index bounds.
            src = ('import SharedReplay\n' + src[:src.index('namespace Packed674.JointBinding')]
                   + src[src.index('namespace Packed674.Layer'):src.index('theorem trial_merkleSize')]
                   + src[src.index('theorem trial_node_range'):])
        for dep in ('Pipeline','Path','Layer','Carry'):
            src = src.replace('import Joint' + dep, 'import Shared' + dep)
        src = src.replace('from JointScan', 'from SharedScan')
        src = src.replace('JointChain', 'SharedChain').replace('JointPrefix','SharedDense')
        (out / f'Shared{module}.lean').write_text(src)


if __name__ == '__main__':
    stage(Path(sys.argv[1]), Path(sys.argv[2]))

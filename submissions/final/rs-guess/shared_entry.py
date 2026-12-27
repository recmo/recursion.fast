"""Connect shared verification to the graded machine and the intermediate tiers."""
from pathlib import Path
import sys


def stage(deps, out):
    for name in ('Unified', 'Entry', 'Finish'):
        src = (deps / f'Joint{name}.lean').read_text()
        if name == 'Unified':
            src = src.replace('import JointPlans', 'import SharedPlans')
            src = src.replace('import JointPipeline', 'import SharedPipeline\nimport SharedAcceptance')
            src = (src[:src.index('  unfold Trial.verify')] +
                   '  exact SharedReader.query_bound vk H c π\n\n' +
                   src[src.index('def extractor'):])
        elif name == 'Entry':
            name = 'Submission'
            src = src.replace('import JointRun', 'import SharedRun').replace(
                'import JointUnified', 'import SharedUnified')
            src = src[:src.index('def sameSlices')] + src[src.index('def outside (c'):]
        else:
            src = src.replace('import JointEntry', 'import SharedSubmission\nimport SharedHeader')
            src = src.replace('expanded_header', 'shared_header')
            src = src.replace('Front.expand', 'SharedLayout.expand').replace(
                'Compact.capture Compact.eval', 'SharedLayout.capture').replace(
                'Compact.capture', 'SharedLayout.capture')
        src = src.replace('TrialEntry', 'SharedEntry').replace('Trial.', 'SharedReader.')
        (out / f'Shared{name}.lean').write_text(src)


if __name__ == '__main__':
    stage(Path(sys.argv[1]), Path(sys.argv[2]))

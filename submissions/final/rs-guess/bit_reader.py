"""Use the existing shared opening with bit-packed authentication paths."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent


def generate():
    src = (HERE / 'SharedReader.lean').read_text()
    trial = (HERE / 'TrialReader.lean').read_text()
    rows = trial[trial.index('def trialOpenRows'):trial.index('/-- The commitment')]
    old = 'live c.path).bind'
    assert rows.count(old) == 1
    rows = rows.replace(old, 'live (8*c.path)).bind')
    rows = rows.replace('(ascend l', '(BitPaths.ascend l').replace('++ header l', '++ BitPaths.header l')
    start = src.index('def trialLast')
    return 'import BitPaths\n' + (src[:start] + rows + src[start:]).replace('Columns14.SharedReader', 'Columns14.BitReader')


if __name__ == '__main__':
    Path(sys.argv[1]).write_text(generate())

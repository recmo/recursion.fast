"""Contract consecutive state lanes per high page, after endpoint_tables.py."""
from pathlib import Path
import sys


def rewrite(text):
    fragment = Path(__file__).with_suffix('.lean.inc').read_text()
    for before, after in (
        ('structure Part where', fragment + '\nstructure Part where'),
        ('t.bottom.run t.cols.1', 't.bottom.runByPage t.cols.1'),
        ('t.top.run t.cols.2', 't.top.runByPage t.cols.2'),
        ('Part.get,runEndpoint_eq,', 'Part.get,Endpoint.runByPage_eq,runEndpoint_eq,'),
    ):
        if text.count(before) != 1:
            raise ValueError(f'expected one {before!r}')
        text = text.replace(before, after)
    return text


def stage(root):
    path = Path(root) / 'lean/SparseTables.lean'
    path.write_text(rewrite(path.read_text()))


if __name__ == '__main__':
    stage(sys.argv[1])

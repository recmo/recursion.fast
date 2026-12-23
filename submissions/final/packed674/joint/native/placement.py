"""Generate the native page map directly from the pinned Lean declarations."""
from pathlib import Path
import re
import sys

source = Path(sys.argv[1]).read_text()
for copy, expected in enumerate([101, 190]):
    text = source.split(f'def comMoves{copy} :', 1)[1].split(':= [', 1)[1].split(']', 1)[0]
    moves = re.findall(r'\((\d+), (\d+), (\d+)\)', text)
    assert len(moves) == expected
    print(f'pub const MOVES{copy}: &[(usize,usize,usize)] = &[')
    for start, dest, length in moves:
        print(f'    ({start},{dest},{length}),')
    print('];')

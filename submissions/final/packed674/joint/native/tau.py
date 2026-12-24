"""Generate the subfield trace-dual basis from the pinned Lean definition."""
from pathlib import Path
import re
import sys

source = Path(sys.argv[1]).read_text()
table = source.split('def tau32FK : Array FK := #[', 1)[1].split(']', 1)[0]
values = re.findall(r'0x[0-9a-fA-F]+', table)
assert len(values) == 32
print('const TAU: [u64;32] = [' + ','.join(values) + '];')

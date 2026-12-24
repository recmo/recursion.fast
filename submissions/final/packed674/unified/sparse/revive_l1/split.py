"""Limit the kernel's live natural-number intermediates by checking band groups."""
import re
from pathlib import Path
import sys


def split(text, size=6):
    ids = re.findall(r"^def (band\d+) : RawBand :=", text, re.M)
    if not ids or 'private theorem group' in text:
        raise ValueError('expected an unsplit grid')
    groups = [ids[i:i+size] for i in range(0,len(ids),size)]
    names = [f'group{i}' for i in range(len(groups))]
    checked = []
    for group, name in zip(groups, names, strict=True):
        checked.append(f'private theorem {name} : [{",".join(group)}].all (fun b => b.check layer widthCap) = true := by decide +kernel')
    match = 'theorem checked : rows.all (fun b => b.check layer widthCap) = true := by decide +kernel'
    if text.count(match) != 1:
        raise ValueError('expected a single combined decision')
    term = ' ++ '.join(f'[{",".join(group)}]' for group in groups)
    return text.replace(match, '\n'.join(checked) + """
theorem checked : rows.all (fun b => b.check layer widthCap) = true := by
  change (""" + term + """).all (fun b => b.check layer widthCap) = true
  simp only [List.all_append, Bool.and_self, """ + ','.join(names) + ']')


if __name__ == '__main__':
    print(split(Path(sys.argv[1]).read_text()), end='')

"""Generate a standalone intermediate reader for linking to staged Lean objects."""
from pathlib import Path
src = Path(__file__).parent
r = (src/'Replay.lean').read_text()
m = (src/'Matrix.lean').read_text()
t = (src/'TestReplay.lean').read_text()
print(r[:r.index('def cfg')].replace('import Matrix','import RecursionFast.Badge'))
print(m[m.index('structure Config'):m.index('-- The two high zero')])
print(r[r.index('def cfg'):r.index('def plan')])
print(r[r.index('def lane76'):])
print('open RecursionFast Packed674.Unified Trial.Replay')
print(t[t.index('def test'):t.index('  for n in')])
print('''  for _ in [0:if old then 1585 else 1624] do
    let n := RFBadge.u64At file off
    unless off+n+40 ≤ file.size do throw <| IO.userError "bad length"
    tr := tr.push (file.extract (off+8) (off+8+n),RFBadge.digestAt file (off+8+n))
    off := off+40+n
  unless off == file.size do throw <| IO.userError "trailing bytes"''')
print(t[t.index('  let v := if old'):])

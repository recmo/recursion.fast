"""Specialize the numeric projections in three #674 WHIR transfer proofs.
Write a full replacement source and a smaller module for differential testing.
"""
from pathlib import Path
w = Path('.lake/674work')
out = w/'reuse'
out.mkdir(exist_ok=True)
name = 'Lvm6Inner4Whir4Ext.lean'
src = (w/'profile120'/name).read_text()
mid = ' rfl'*14
fin = ' rfl'*6
for mode in ['Leaf4_t8','Pure4_t7']:
    key = 'midOKS_transfer lad'+mode+'_ok_120.1'
    assert src.count(key+mid)==1
    src = src.replace(key+mid, key+' rfl'*7+
        '\n    (Eq.refl 16390) (Eq.refl 516) (Eq.refl 14) (Eq.refl 27) rfl rfl rfl')
key = 'finOKS_transfer ladLeaf4_t8_ok_120.2'
assert src.count(key+fin)==1
src = src.replace(key+fin,key+' rfl'*4+' (Eq.refl 516) (Eq.refl 20)')
(out/name).write_text(src)
def fragment(start, stop):
    return src[src.index(start):src.index(stop,src.index(start))]
test = ('import Lvm6Inner4Whir4Ext\n' +
    fragment('namespace Lvm6.Inner4Ary.Whir4Ext','/-! ## 1.') +
    fragment('private theorem hread_vals4KStd','/-- Standard Cantor-basis (`Lvm6.Whir`) 2-OOD') +
    fragment('private theorem eOod2T_congr','/-- Standard Cantor-basis 2-level') +
    'end Lvm6.Inner4Ary.Whir4Ext\n')
(out/'Fast674.lean').write_text(test)

# Insert the generic size lemma in the original module, before its client.
# PackedSize itself remains a separately checkable development module.
budget = (w/'profile120'/'CombinedBudget.lean').read_text()
proof = (Path(__file__).parent/'overlay'/'PackedSize.lean').read_text()
start = budget.index('theorem sizeFinal :')
stop = budget.index('theorem fuel_covers_final')
replacement = proof[proof.index('-- Keep'):proof.index('end Packed674')].replace(
    'theorem baseSize :','theorem sizeFinal :')
(out/'CombinedBudget.lean').write_text(budget[:start]+replacement+'\n'+budget[stop:])

"""Install the boosted middle-layer cover after the RS130 and by_band passes."""
import argparse
from pathlib import Path
from runpy import run_path


ROOT = Path(__file__).parent
split = run_path(str(ROOT / "split.py"))["split"]
LAYERS = {1:(16903,12000,442014,4,1434452,82408), 2:(1238,1000,12056222,3,415237,113045)}


def once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f'expected exactly one occurrence of {old!r}')
    return text.replace(old, new)


def stage(lean, l2=False):
    lean = Path(lean)
    bands = lean/'PackedBands.lean'
    marked = lean/'PackedBundle0320.lean'
    source = marked.read_text()
    proofs = bands.read_text()
    updates = {}
    bridge = (ROOT/'MarkedGuess.lean.inc').read_text()
    branches = []
    for layer in ((1, 2) if l2 else (1,)):
        old,m,N,p,r,e = LAYERS[layer]
        name = f'PackedBandLayer{layer}.lean'
        grid = (ROOT.parent/f'revive_l{layer}'/name).read_text()
        if f',{m},{N},{e}⟩' not in grid:
            raise ValueError(f'wrong grid for layer {layer}')
        updates[lean/name] = split(grid)
        source = once(source, f'then {old}' if layer==1 else f'else {old}',
                      f'then {m}' if layer==1 else f'else {m}')
        proofs = once(proofs, f'theorem covered{layer} : bandsOK rows{layer} = true := by decide +kernel\n', '')
        branches.append(f"""  by_cases h{layer} : l = {layer}
  · subst l
    refine marked_guess hw {layer} {N} {p} {r} {e} Guess.L{layer}.certifiedCover
      (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
    norm_num [Packed674.Recovery.degree]""")
    if l2:
        source = source[:source.index('def power (l : Fin 3)')] + source[source.index('private abbrev WidthSite'):]
        proofs = proofs[:proofs.index('namespace Lvm6.Balanced.Adaptive.DensePrefix')]
        last = '  fin_cases l <;> contradiction\n'
    else:
        source = once(source, '(h : MarkedFamily x) (hl : l ≠ 0) :', '(h : MarkedFamily x) (hl : l ≠ 0) (h1 : l ≠ 1) :')
        source = once(source, 'first | exact (hl rfl).elim | decide +kernel',
                      'first | exact (hl rfl).elim | exact (h1 rfl).elim | decide +kernel')
        source = source[:source.index('def packedCovers :')] + source[source.index('private abbrev WidthSite'):]
        last = source[source.index('  suffices bound : (univ.filter (Witnessed l))'):source.index('def wordEquiv :')]
        last = once(last, '.witnessed hl⟩', '.witnessed hl h1⟩')
        last = once(last, '    exact packedCovers l hl', '''    have h2 : l = 2 := by fin_cases l <;> first | rfl | contradiction
    subst l
    exact layerCover 2 rows2 covered2 checked2''')
    source = source[:source.index('  suffices bound : (univ.filter (Witnessed l))')] + '\n'.join(branches)+'\n'+last+'\n'+source[source.index('def wordEquiv :'):]
    source = once(source, 'theorem marked [Fintype Word]', bridge+'\ntheorem marked [Fintype Word]')
    updates[bands] = proofs
    updates[marked] = source
    for path, text in updates.items():
        path.write_text(text)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lean', type=Path)
    parser.add_argument('--l2', action='store_true')
    args = parser.parse_args()
    stage(args.lean,args.l2)

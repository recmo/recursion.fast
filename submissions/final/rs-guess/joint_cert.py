"""Generate Lean list-bound modules from integer covers, without changing scored sources."""
import argparse
from contextlib import redirect_stdout
from fractions import Fraction as F
import json
from math import ceil, comb
from pathlib import Path
import re
import subprocess

import generate as gen
from joint import K
from layer_search import REF, configure, regions, pool, lp

# Old numerical parameters of the three #1128 witness proofs. Retain the
# proof structure, instantiate the shorter degrees and invoke ColumnSelection.
OLD = [
    [32774,13631488,136000,75,3284989,65548,120000,89703,2870524,159853790,81951,38773],
    [2052,4980736,10400,77,982738,5029,12323,653772,57802725,7366489248,82408,57141],
    [132,3407872,935,76,481112,211,335,234935,1533848,12367239,113045,89496],
]
NS = 'Lvm6.Balanced.Adaptive.DensePrefix'


def replace_numbers(s, numbers):
    return re.sub(r'\b[0-9]+\b',lambda m:str(numbers.get(int(m[0]),m[0])),s)


def template(name,i):
    src = subprocess.check_output(['git','show',f'{REF}:submissions/final/lean/{name}.lean'],text=True)
    return src.split('\nnamespace ')[i+1].split('\n',1)[1].split('end '+NS)[0]


def trial(line,k):
    t = int(line.split('⟨')[1].split(',')[0])
    z,x,g,r = [F(a,b+1) for a,b in (map(int,p.split(',')) for p in
               re.findall(r'⟨([0-9,]+)⟩',line)[:4])]
    recip = 1/(1+comb(t,2)*z*(x+F(k-1,2**64))+g*((1+r)**t-1-t*r-comb(t,2)*r*r))
    e = recip.denominator.bit_length()-recip.numerator.bit_length()
    if recip*2**e < 1:
        e += 1
    return line.rsplit('⟨',1)[0]+f'⟨{int(recip*2**(100+e))},0,{e}⟩⟩'


def emit(data):
    i,n,m,bits,rows = (data[key] for key in ('layer','n','m','bits','rows'))
    configure(i,n)
    k = K[i]
    gen.n,gen.k,gen.d = n,k,k-1
    parts=list(regions(i,n,m,bits))
    counts=list(map(len,rows))
    assert len(rows)==3 and 0<sum(counts)<=256
    nums = [k,n,m,bits,ceil(F(n*k,m)),parts[0][2],parts[1][2],
            *(a for a,_,_ in parts),parts[0][1],parts[-1][1]]
    sub=dict(zip(OLD[i],nums,strict=True))
    sub[OLD[i][0]-1]=k-1
    label=f'ShortLayer{i}'
    print('import ColumnBound\nimport ColumnCharges\nimport ColumnSelection\nimport PackedBundle0320\n')
    print(f'namespace {NS}.{label}')
    print(replace_numbers(template('RS130Width',i).split('variable {A')[0],sub))
    print('end')
    witness=replace_numbers(template('RS130WidthWitness',i),sub)
    witness=witness.replace('selectWidth_marks univ',f'''Columns14.selectWidth_marks (k := {k}) (by norm_num)
    widthCost allowance cost_pos (by intro w; unfold allowance; split_ifs <;> norm_num)
    width_factor univ''')
    print(witness)
    print(f'end {NS}.{label}\nnamespace {NS}.Guess.{label}')
    print('set_option maxHeartbeats 15000000\nset_option maxRecDepth 16384')
    print('set_option exponentiation.threshold 32768\nnoncomputable section')
    names={}
    used={j for group in rows for row in group for j,_ in row[-1]}
    lines=[line for line in pool(i) if line.startswith('def test')]
    for j in sorted(used):
        t,_,a,b,v,*_=lp.trials[j]
        names[t,a,b,v]=lines[j].split()[1]
        print(trial(lines[j],k))
    charges=[]
    for z,((N,e,W),group) in enumerate(zip(parts,rows)):
        print(f'namespace R{z}\ndef layer : Layer := ⟨{n},{k-1},{m},{N},{e}⟩\ndef widthCap : Nat := {W}')
        for idx,(H,B,J,lo,hi,terms) in enumerate(group):
            tests=[(lp.trials[j][0],w,*lp.trials[j][2:]) for j,w in terms]
            gen.emit_band(idx,(H,B,J,lo,hi,tests),names,m,e,N,W,individual=False)
        print('def rows := ['+','.join(f'band{j}' for j in range(len(group)))+']')
        print('theorem covered : bandsOK rows = true := by decide +kernel')
        print('theorem checked : rows.all (fun b => b.check layer widthCap) = true := by decide +kernel')
        print('def certifiedCover := layerCover layer widthCap rows covered checked')
        print(f'end R{z}')
        charges.append(f'  have h{z} := charge {W} {N} {e} {len(group)} Guess.{label}.R{z}.certifiedCover (by rfl) s')
    print(f'end\nend {NS}.Guess.{label}')
    src=Path('../lean/ColumnBound.lean').read_text()
    src=src[src.index('namespace Lvm6.'):]
    src=src[:src.index('/-- A single selection')]+src[src.index('theorem list_bound_exact'):]
    src=src[:src.index('  have h0 := charge')]+'''CHARGES
  have total := Guess.join_charges s h0 (Guess.join_charges s h1 h2)
  rw [show (ROWCOUNTS : Nat) = 176 by decide] at total
'''+src[src.index('  refine (Nat.mul_le_mul_right (2^264) (card_le_card (s := s)'):]
    src=replace_numbers(src,{8388608:n,24837:k-1,24838:k,100068:m,65:bits,176:sum(counts)})
    src=src.replace('ROWCOUNTS',f'{counts[0]}+({counts[1]}+{counts[2]})')
    src=src.replace('Columns14Bound',label+'Bound').replace('Columns14.',label+'.')
    src=src.replace('open DensePrefix.Columns14 in','open DensePrefix.'+label+' in')
    src=src.replace('list_bound_100068','list_bound').replace('CHARGES','\n'.join(charges))
    # Keep the sample types syntactically identical in the three bounds.
    # Comparing different enumerations by reduction can expand millions of sites.
    src=src.replace(f'abbrev Site := Fin {n}',f'local notation "Site" => Fin {n}')
    src=src.replace('local instance wordFintype : Fintype Word := Fintype.ofEquiv _ wordEquiv.symm',
                    'attribute [local instance] Columns14Bound.wordFintype')
    print(src.rstrip())


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('cover',type=Path)
    p.add_argument('out',type=Path)
    args=p.parse_args()
    with args.out.open('w') as f,redirect_stdout(f):
        emit(json.loads(args.cover.read_text()))

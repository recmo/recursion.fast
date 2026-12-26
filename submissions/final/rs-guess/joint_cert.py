"""Generate the shortened list bounds and the 15/12/9 Lean certificate in a scratch directory."""
import argparse
from contextlib import redirect_stdout
from fractions import Fraction as F
import json
from math import ceil, comb
from pathlib import Path
import re
import subprocess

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
    from layer_search import REF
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
    import generate as gen
    from joint import K
    from layer_search import configure, regions, pool, lp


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
        # A single reduction of the entire last region exceeds the harness
        # address-space limit. Give each band its own kernel reduction.
        individual = (i, z) == (2, 2)
        for idx,(H,B,J,lo,hi,terms) in enumerate(group):
            tests=[(lp.trials[j][0],w,*lp.trials[j][2:]) for j,w in terms]
            gen.emit_band(idx,(H,B,J,lo,hi,tests),names,m,e,N,W,individual=individual)
        print('def rows := ['+','.join(f'band{j}' for j in range(len(group)))+']')
        print('theorem covered : bandsOK rows = true := by decide +kernel')
        checked = 'theorem checked : rows.all (fun b => b.check layer widthCap) = true := by'
        if individual:
            print(checked)
            print('  simp only [rows,List.all_cons,List.all_nil,Bool.and_self,' +
                  ','.join(f'ok{j}' for j in range(len(group))) + ']')
        else:
            print(checked + ' decide +kernel')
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


def adaptive(out):
    """Generate the adaptive probability and extractor proofs through TrialEntry.certified."""
    d=Path(__file__).resolve().parents[1]/'lean'
    out.mkdir(parents=True,exist_ok=True)
    # Keep total per-query units at 1895, reserving 54 for retroactive hits.
    s=(d/'PackedBundle0304.lean').read_text()
    s=s.replace('Packed674.Binding','Packed674.JointBinding').replace('Packed674.Machine','Packed674.JointLedger').replace('Params17BS Binding Finset','Params17BS JointBinding Finset')
    s=replace_numbers(s,{12020:8120,100088:112020,1020:770,1885:1841})
    s=s.replace('if t < 2 then 23 else 22','if t = 0 then 24 else 22').replace('then 17 else if t = 1 then 11','then 15 else if t = 1 then 12').replace('w < 31 then 10 else 0','w < 31 then 54 else 0')
    (out/'JointBinding.lean').write_text(s)

    def part(k,a,b):
        s=(d/f'PackedBundle{k:04d}.lean').read_text()
        i=s.index(a)
        return s[i:s.index(b,i)]
    late=part(323,'section ScopePackedLateBad','end ScopePackedLatePrice')+'end ScopePackedLatePrice\n'
    late=late[:late.index('/-- Account for both')]+'def paidLimit (l : Layer) := Columns14.Trial.ticket l\n\n'+late[late.index('def paid ('):]
    late+=part(359,'section ScopePackedLatePool','section ScopePackedHistoryPost')
    late=late.replace('l.count','(Columns14.Trial.sites l)').replace('l.height','(Columns14.Trial.depth l)').replace('l.width i','Columns14.Trial.width l i').replace('(tree k).width i','Columns14.Trial.width (tree k) i').replace('[width]','[Columns14.Trial.width]').replace('10 *','54 *').replace('mul_left 10','mul_left 54')
    retro=part(359,'section ScopePackedRetro\n','section ScopePackedHistoryLayers')+part(359,'section ScopePackedRetroLaw','section ScopePackedHistoryStack')
    retro=retro.replace('namespace Packed674.Binding\n','namespace Packed674.JointBinding\nopen JointLedger\n').replace('end Packed674.Binding','end Packed674.JointBinding')
    linked=part(301,'inductive Linked','def Valid (l : Layer)').replace('l.pair','Columns14.Trial.pair l')
    retro=retro.replace('def charge (L',linked+'''def canonical (l : Layer) (pre : Log) (root : Digest) (i : Nat) : Option Digest :=
  if h : ∃ d, Linked l root pre i d then some (trimMchg (Columns14.Trial.width l i) h.choose) else none

def charge (L''').replace('(tree k).width i','Columns14.Trial.width (tree k) i')
    src='import JointBinding\nimport JointDraw\nimport PackedBundle0359\n\n'+(late+retro).replace('Packed674.Late','Packed674.JointLate')
    src+='''
#print axioms Packed674.JointLate.prob_bad_le
#print axioms Packed674.JointBinding.retro_law
#print axioms Packed674.JointLedger.binding_step
#print axioms Packed674.JointLedger.binding_step_release
'''
    src=src.replace(': RetroLaw retro', ': JointLedger.RetroLaw retro').replace(
        'unfold charge retroUnits','unfold charge JointLedger.retroUnits').replace(
        '(canonical (tree ⟨t,h.1⟩))','(JointBinding.canonical (tree ⟨t,h.1⟩))')
    src+='''
namespace Packed674.Columns14.Trial
open RecursionFast JointBinding JointLedger Machine
open scoped NNReal Classical
noncomputable section

theorem depth_eq (l : Layer) : depth l = height l.idx := by cases l <;> decide

theorem label_eq (l : Layer) (i : Nat) :
    width l i = bytes l.idx i.log2 := by
  cases l <;> simp [width,bytes,Layer.idx,depth,height] <;> repeat' first | rfl | split | omega

theorem allowance_eq (l : Layer) : allowance l = baseAllow l.idx := by cases l <;> decide

theorem count_eq (l : Layer) : queries l = drawsOf l.idx := by cases l <;> decide

theorem charge_eq (l : Layer) (L : Log) :
    charge l (truncHitWeight l.idx L) = treeExcess l.idx L := by
  unfold charge multiplier treeExcess bankMult
  rw [allowance_eq,count_eq]
  rfl

def drawSet (l : Layer) (L : Log) (S : Finset Nat) :=
  if S.card ≤ allowance l + truncHitWeight l.idx L then S else ∅

theorem drawSet_bound (l : Layer) (L : Log) (S : Finset Nat) :
    (drawSet l L S).card ≤ allowance l + truncHitWeight l.idx L := by
  unfold drawSet
  split <;> [assumption; simp]

def pricedDraw (l : Layer) (L : Log) (S : Finset Nat) : Test :=
  drawTest l _ _ (drawSet_bound l L S)

theorem pricedDraw_excess (l : Layer) (L : Log) (S : Finset Nat) :
    (pricedDraw l L S).excess ≤ logExcess L := by
  unfold pricedDraw drawTest
  dsimp only
  rw [charge_eq]
  exact treeExcess_le_logExcess (by cases l <;> decide) L

theorem pricedDraw_live {l : Layer} {L pre tail : Log} {S : Finset Nat}
    {out : List Nat} {last state a : Digest} {q nonce : ByteArray}
    (size : S.card ≤ allowance l + truncHitWeight l.idx L)
    (clean : ¬ Lvm.FS.FullBad ((pre ++ [(q,a)]) ++ tail))
    (hq : q = Lvm.digestBytes state ++ nonce)
    (h : (trialDraw l state nonce).runLog ((pre ++ [(q,a)]) ++ tail) = some (some (out,last))) :
    Future.run ((pricedDraw l L S).run a) tail = .done (decide (Future.inside S out)) := by
  change Future.run (drawFuture l (drawSet l L S) a) tail = _
  rw [drawSet,ite_eq_left size]
  exact draw_run S clean hq h

end
end Packed674.Columns14.Trial
#print axioms Packed674.Columns14.Trial.pricedDraw_excess
#print axioms Packed674.Columns14.Trial.pricedDraw_live
'''
    (out/'JointLate.lean').write_text(src)
    domain(d,out)


def domain(d,out):
    def clip(m,a,b):
        s=(d/(m+'.lean')).read_text()
        i=s.index(a)
        return s[i:s.index(b,i)]
    src='''import JointPrice
import JointLate
import PackedJoint
import PackedBundle0343
namespace Packed674.Columns14.JointDomain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.V Lvm6.X Lvm6.Balanced LeanVM.Parameters Polynomial Finset
open Adaptive.DensePruning Table
open LatePoint (Coordinate lanes lanes_injective)
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
noncomputable section
abbrev domainSize := JointPrice.points
abbrev Position (l : Fin 3) := Fin (domainSize l)
'''
    src+=clip('PackedDigest','abbrev Hidden ','local instance').replace(' lanes', ' LatePoint.lanes')
    src+=clip('PackedJoint','abbrev Block','theorem triple_count')
    src+=clip('PackedBundle0323','def keys : Finset ByteArray','end\nend Lvm6.Balanced.PackedTable')
    src+='''
attribute [local instance] Columns14Bound.wordFintype
attribute [local irreducible] Finset.univ Fintype.card Finset.card
open JointPrice
def words : Completion [] ≃
    ((Fin 15204352 → Word) × (Fin 3801088 → Word) × (Fin 2752512 → Word)) := Equiv.prodCongr (iid 0) (Equiv.prodCongr (iid 1) (iid 2))
local notation "bad" => (badProduct
  (exceptional (ShortLayer0Bound.Bad 77 112000))
  (exceptional (ShortLayer1Bound.Bad 77 8100))
  (exceptional (ShortLayer2Bound.Bad 76 750)))
private theorem liftEvent {X Y : Type} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (s : Finset Y) (h : s.card * 2^264 ≤ (37+11+(43+1)+(31+1)) * Fintype.card Y) :
    ∃ S : Finset X, S.card * 2^264 ≤ 124 * Fintype.card X ∧ ∀ x, e x ∈ s → x ∈ S := by
  refine ⟨s.map e.symm.toEmbedding, ?_, fun x hx => mem_map.mpr ⟨e x,hx,e.symm_apply_apply _⟩⟩
  rw [card_map,Fintype.card_congr e]
  exact h

private theorem event :
    ∃ S : Finset (Completion []), S.card * 2^264 ≤ 124 * Fintype.card (Completion []) ∧
      ∀ x, words x ∈ bad → x ∈ S :=
  liftEvent (X := Completion []) (Y := (Fin 15204352 → Word) × (Fin 3801088 → Word) × (Fin 2752512 → Word))
    words bad JointPrice.joint

def excluded := event.choose
theorem joint : excluded.card * 2^264 ≤ 124 * Fintype.card (Completion []) :=
  event.choose_spec.1

theorem lists {z : Completion []} (hz : z ∉ excluded) :
    ListLimit (words z).1 24837 112000 77 ∧
    ListLimit (words z).2.1 1555 8100 77 ∧
    ListLimit (words z).2.2 100 750 76 :=
  JointPrice.joint_lists (fun h => hz (event.choose_spec.2 z h))

theorem few {z : Completion []} (hz : z ∉ excluded) :
    ¬ Repeats 16 (words z).1 ∧ ¬ Repeats 16 (words z).2.1 ∧ ¬ Repeats 16 (words z).2.2 := by
  have h : words z ∉ bad := fun h => hz (event.choose_spec.2 z h)
  simp only [badProduct, exceptional, mem_union, mem_product, mem_univ, mem_filter,
    true_and, and_true, not_or] at h
  exact ⟨h.1.1.2,h.1.2.2,h.2.2⟩
'''
    src+=(clip('PackedRisk','private theorem initial_aux','theorem risk_initial')+clip('ColumnLaw','def risk14','attribute [local irreducible] projected')).replace('3 * 2^32 + 3','124').replace('288','264').replace('Lvm6.Balanced.PackedTable.initial_aux','initial_aux')
    src+='''end
end Packed674.Columns14.JointDomain
#print axioms Packed674.Columns14.JointDomain.initial
#print axioms Packed674.Columns14.JointDomain.step
'''
    (out/'JointDomain.lean').write_text(src)

    src='''import JointDomain
namespace Packed674.Columns14.JointDomain
open RecursionFast Lvm Lvm6 Lvm6.Balanced Table Adaptive.DensePruning Finset
open LatePoint (Coordinate)
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Whir4Ext
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
set_option linter.constructorNameAsVariable false
'''
    src+=clip('PackedCompletion','def block (','attribute [local irreducible] three projected')
    src+=clip('PackedBundle0343','def coordinates (','end Packed674.Machine').replace('PackedTable.projected','projected').removesuffix('end\n')
    src+='''
attribute [local irreducible] three projected keys
variable {n r : ℕ}
'''
    # Ordered-pair encoding from #1131, PackedBundle0312 at a43c1c28.
    src+='''-- A repeat always names a strictly earlier mate. Store the pair in either
-- order and also recover one free bit per repeat from the order. This works
-- without any restriction on whether different pairs share an index.
def mateOrder (x y : Fin n) (d : Bool) :=
  if d then (x,y) else (y,x)

theorem mateOrder_inj {x y u v : Fin n} {a b : Bool}
    (hxy : y < x) (huv : v < u)
    (e : mateOrder x y a = mateOrder u v b) : x = u ∧ y = v ∧ a = b := by
  cases a <;> cases b <;> simp [mateOrder] at e ⊢ <;> omega

theorem ordered_count (n r : ℕ) (S : Type) [Fintype S] :
    Fintype.card {w : Fin n → S // Repeats r w} * Fintype.card S ^ r * 2^r ≤
      (n*n) ^ r * Fintype.card S ^ n := by
  let Bad := {w : Fin n → S // Repeats r w}
  have hw (w : Bad) := w.property
  unfold Repeats at hw
  choose a b hi he using hw
  let enc : (Bad × (Fin r → S)) × (Fin r → Bool) →
      (Fin r → Fin n × Fin n) × (Fin n → S) :=
    fun p ↦ (fun i => mateOrder (a p.1.1 i) (b p.1.1 i) (p.2 i),
      overwrite (a p.1.1) p.1.1.val p.1.2)
  have hinj : Function.Injective enc := by
    rintro ⟨⟨w,v⟩,d⟩ ⟨⟨w',v'⟩,d'⟩ h
    simp only [enc, Prod.mk.injEq] at h
    have e (i : Fin r) := mateOrder_inj (he w i).1 (he w' i).1 (congrFun h.1 i)
    have ha := funext fun i => (e i).1
    have hb := funext fun i => (e i).2.1
    have hd := funext fun i => (e i).2.2
    have h' := he w'
    have eq := h.2
    rw [← ha,← hb] at h'
    rw [← ha] at eq
    obtain ⟨e₁,e₂⟩ := recover (hi w) (he w) h' eq
    exact Prod.ext (Prod.ext (Subtype.ext e₁) e₂) hd
  simpa only [Bad,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using
    Fintype.card_le_of_injective enc hinj

theorem ordered_scale (n r : Nat) (hn : n ≤ 2^24) (S : Type) [Fintype S]
    (hs : Fintype.card S = 2^64) :
    Fintype.card {w : Fin n → S // Repeats r w} * 2^(17*r) ≤ Fintype.card S ^ n := by
  have hn' : n*n ≤ 2^48 :=
    (Nat.mul_le_mul hn hn).trans (by decide)
  have ex : (2:Nat)^(17*r) * 2^(48*r) = Fintype.card S ^ r * 2^r := by
    rw [hs,← pow_add,← pow_mul,← pow_add,show 17*r+48*r = 64*r+r by omega]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2:Nat)^(48*r) by positivity)
  rw [Nat.mul_assoc,ex,← Nat.mul_assoc]
  apply (ordered_count n r S).trans
  rw [Nat.mul_comm (Fintype.card S ^ n),pow_mul 2 48]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn' r)



'''
    src+=clip('PackedBundle0343','theorem repeat_scale','  apply Nat.le_of_mul_le_mul_right').replace('2^23','2^24').replace('18*r','17*r')+'  exact ordered_scale n r hn S hs\n\n'
    src+=clip('PackedBundle0343','def multiSetAt','end\nend Packed674.Machine').replace('18*r','17*r').replace('PackedTable.projected','projected').replace('Lvm6.Balanced.PackedTable.outside','outside').replace('Charts.','Machine.Charts.')
    src+=clip('PackedBundle0343','attribute [local irreducible] keys multi','end\nend Packed674.Machine').replace('2^18','2^17').replace('2^36','2^34')
    src=src.replace(':= recover (hi',':= Lvm6.Balanced.recover (hi').replace('irreducible] keys multi','irreducible] multi')
    src+='''end
end Packed674.Columns14.JointDomain
#print axioms Packed674.Columns14.JointDomain.mask_initial
#print axioms Packed674.Columns14.JointDomain.mask_martingale
#print axioms Packed674.Columns14.JointDomain.choices_le
'''
    (out/'JointMask.lean').write_text(src)

    # Law
    src='''import JointMask
import PackedBundle0362
namespace Packed674.Columns14.JointDomain
open RecursionFast RecursionFast.PaperTheorem Lvm Lvm.FS Lvm.Bip Lvm.T Lvm.X Lvm6 Lvm6.UnifiedPot
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Whir4Ext
open CombinedCert Lvm.Nb Finset
open Machine (clean Quiet withDomain quiet_first joint_small variable_bound LoadBudget joint_arithmetic joint_release_arithmetic)
open JointBinding JointLedger
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
set_option exponentiation.threshold 1024
set_option linter.constructorNameAsVariable false
local notation "N" => ((2 : ℝ≥0)^256)
'''
    src+=clip('PackedBundle0343','def jointRate (','end\nend Packed674.Machine').replace('joint f','Machine.joint f').replace('joint,','Machine.joint,')
    src+=clip('PackedBundle0343','theorem packed_rate','end\nend Packed674.Machine').replace('joint f','Machine.joint f').replace('[joint,','[Machine.joint,')
    src=src.replace('unfold joint clean','unfold Machine.joint clean')
    src+=clip('PackedBundle0354','theorem merkle_size (h','theorem merkle_skip').replace('theorem merkle_size','theorem merkle_size {q : ByteArray}').replace('theorem merkle_quiet','theorem merkle_quiet {q : ByteArray}')
    src+=clip('PackedBundle0354','def planDebit (','theorem plans_step_mc')
    src=src.replace('jointUnits_none L eq','jointUnits_none L (q := q) eq').replace('merkle_quiet L eq','merkle_quiet (q := q) L eq')
    src+='''
structure Budget (p : Log → ℝ≥0) : Prop where
  empty : p [] = 0
  step : ∀ {L : Log} {q : ByteArray}, ¬FullBad L → q ∉ L.map Prod.fst →
    ∑ d : Digest, p (L ++ [(q,d)]) ≤ (p L + planDebitMc L q) * 2^256

'''
    src+='attribute [local irreducible] risk14 maskRate\n'
    src+=clip('ColumnLaw','def potential (e : Events)','theorem terminal_separate').replace('Plans.value (plans e)','p').replace('(e : Events)','(p : Log → ℝ≥0)').replace('potential e','potential p').replace('Domain.initial','initial').replace('Domain.step','step').replace('Plans.zero _ _ (by simp)','budget.empty').replace('Policy.plans_step_mc e','budget.step').replace('(retro : Log → Prop) (hr : RetroLaw retro)','(budget : Budget p) (retro : Log → Prop) (hr : RetroLaw retro)')
    src=src.replace('jointUnits_none L eq','jointUnits_none L (q := q) eq').replace('merkle_quiet L eq','merkle_quiet (q := q) L eq')
    src+=clip('PackedBundle0363','theorem small (G','end\nend Packed674.Binding').replace('Packed674.Late.', 'Packed674.JointLate.')
    src+='''
theorem law {p : Log → ℝ≥0} (b : Budget p) :
    MaskLaw (potential p (bindingCost retro)) := jointLaw p b retro retro_law
end
end Packed674.Columns14.JointDomain
#print axioms Packed674.Columns14.JointDomain.law
#print axioms Packed674.Columns14.JointDomain.variable_ks
'''
    (out/'JointLaw.lean').write_text(src)


    # Plans
    src='''import JointLaw
import Batteries.Tactic.OpenPrivate
open private Packed674.Machine.schedule_demands_excess_le from PackedBundle0361
namespace Packed674.Columns14.JointDomain
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary.Whir4Ext
open Lvm6.Balanced Lvm6.Balanced.Table Finset JointBinding JointLedger
open Machine (Future Quiet Test Dispatch demands schedule selectTest chooseTest tree merkle_plan)
open Machine.Future (Plan capital advance track track_add risk totalRisk)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
set_option exponentiation.threshold 1024
set_option linter.constructorNameAsVariable false
attribute [local irreducible] keys maskLimit
'''
    src+=clip('PackedBundle0343','def Separate (p : Plan)','end\nend Packed674.Machine.Future')
    src+=clip('PackedBundle0343','def Away : Future','theorem more_away')
    src+=clip('PackedBundle0343','theorem advance_away','end\nend Packed674.Machine.Future')
    src+=clip('PackedBundle0344','abbrev Plans :=','end Plans').replace('Future.Separate','Separate')+'end Plans\n'
    src+=clip('PackedBundle0344','theorem Plans.zero','end\nend Packed674.Machine')
    src+=clip('PackedBundle0361','def primary (u','def packedPolicies').replace('by unfold maskLimit; split_ifs <;> decide','mask_pos u')
    src+=clip('ColumnLaw','def drawAt :','def drawTest (k').replace('t.excess = 0}', 't.excess = 0 ∧ ∀ a, Away (t.run a)}')
    src+='''
def drawTest (k : Fin 3) (pre : Log) (S : Finset Nat) : Test :=
  Trial.pricedDraw (tree k) pre S

theorem draw_excess (k : Fin 3) (pre : Log) (S : Finset Nat) :
    (drawTest k pre S).excess ≤ logExcess pre := Trial.pricedDraw_excess ..

open Trial (more)
'''
    s=(d.parent/'rs-guess/JointDraw.lean').read_text()
    src+=s[s.index('theorem more_away'):s.index('def charge (l')]
    src+=clip('ColumnLaw','variable (e : Events)\ndef issue','def plans : Plans')
    src+='''
def plans : Plans := fun u i => schedule (demands (issue e u i))

theorem issue_away (u : Assignment keys) (i : Fin (maskLimit u)) (L : Log)
    (q : ByteArray) (t : Log) (a : Digest) : Away ((issue e u i L q t).run a) := by
  unfold issue
  split
  · split
    · change Away (Trial.drawFuture _ _ a)
      rw [Trial.drawFuture]
      split
      · exact more_away ..
      · rw [Away]; trivial
    · exact True.intro
  · exact (e.ordinary u i L q t).property.2 a

theorem plans_separate (u : Assignment keys) (i : Fin (maskLimit u)) : Separate (plans e u i) := by
  apply separate_of_away
  · intro L q a
    change Away ((selectTest (demands (issue e u i)) L q).run a)
    unfold selectTest chooseTest
    split_ifs with h ex
    · have eq := ex.choose_spec
      unfold demands at eq
      erw [eq]
      split
      · exact True.intro
      split
      · exact issue_away ..
      · exact True.intro
    · exact True.intro
    · exact True.intro
  intro L q a hq
  have short : ¬ (Quiet L q ∧ 32 ≤ q.size) := by rw [key_length hq]; omega
  simp only [plans,schedule,selectTest,ite_eq_right short,Test.skip]

'''
    src+=clip('ColumnLaw','theorem excess_le (u','theorem merkle_plans').replace('.property.le','.property.1.le').replace('.property]', '.property.1]').replace('rw [ite_eq_left rfl,draw_excess]', 'rw [ite_eq_left rfl]; exact draw_excess ..')
    src+=clip('PackedBundle0354','theorem merkle_skip','theorem merkle_plan')
    src+=clip('ColumnLaw','theorem merkle_plans','theorem unchained_plans').replace('Future.key_length','key_length').replace('Future.Separate','Separate').replace('plans_separate (fun u i => demands (issue e u i))','plans_separate e')
    src+='''
theorem budget : Budget (Plans.value (plans e)) where
  empty := Plans.zero _ _ (by simp)
  step hb hf := plans_step_mc e hb hf

theorem priced : MaskLaw (potential (Plans.value (plans e)) (bindingCost retro)) :=
  law (budget e)
end
end Packed674.Columns14.JointDomain
#print axioms Packed674.Columns14.JointDomain.priced
'''
    src=src.replace('schedule (demands','Machine.schedule (demands').replace('[plans,schedule,','[plans,Machine.schedule,').replace('  obtain ⟨l,_,hl⟩', '  unfold keys at hq\n  obtain ⟨l,_,hl⟩')
    (out/'JointPlans.lean').write_text(src)


    # Unified
    src='''import JointPlans
import JointPipeline
import UnifiedSecurity
namespace Packed674.Columns14.JointDomain
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.CombinedCert Lvm.Nb
open Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Whir4Ext
open Lvm6.Balanced Lvm6.Balanced.Table Finset JointBinding JointLedger
open Machine (Future Chain merkle_plan unchained_skip clean withDomain load_budget)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option exponentiation.threshold 1024
set_option linter.constructorNameAsVariable false
attribute [local irreducible] keys maskLimit risk14 Plans.value bindingCost

open FiatShamir in
'''
    src+=clip('UnifiedCharge','theorem combine {','end\nend Packed674.FiatShamir')
    src+='variable (e : Events) {L : Log} {q : ByteArray}\n'
    src+=clip('ColumnLaw','theorem unchained_plans','end\nend Packed674.Columns14.Policy').replace('Future.key_length','key_length')
    src+=clip('ColumnLaw','theorem terminal_separate','theorem unifiedLaw').replace('potential e','potential (Plans.value (plans e))').replace('Domain.step','step').replace('Policy.unchained_plans','unchained_plans')
    src+='''
def price (e : Events) := potential (Plans.value (plans e)) (bindingCost retro)

theorem unifiedLaw : MaskLaw (FiatShamir.combined (price e)) :=
  combine (priced e) (terminal_separate e retro_law)

def Good (u : Assignment keys) := projected [] u ∉ excluded
'''
    src+=clip('PackedBundle0345','def lossOf (bad','theorem plans_outside')
    src+=clip('ColumnLaw','theorem plans_outside','end\nend Packed674.Columns14.Domain').replace('unmarked_table _ hu','hu')
    src+=clip('ColumnLaw','theorem choose {e : Events}','end\nend Packed674.Columns14.Policy').replace('Binding.retro','retro').replace('potential e','potential (Plans.value (plans e))').replace('Domain.plans_outside','plans_outside')
    src+='''
theorem queries (vk : Digest) (H : ByteArray → Digest) (c : Digest) (π : Proof) :
    ((Trial.verify vk c π).queries H).length ≤ qVlvm := by
  unfold Trial.verify
  split
  · simp [OProg.queries]
  dsimp only
  split
  · simp [OProg.queries]
  · exact limit_queries H _ _

def extractor (outside : Digest → Proof → Log → Option Wit) :=
  Unified.Machine.E Tagged.trial_terminal outside

theorem secure (vk : Digest) (R : Digest → Wit → Prop)
    (outside : Digest → Proof → Log → Option Wit)
    (recover : ∀ L c π, L.length ≤ logCap → ¬ (BadOff L ∨ JointLate.Bad L) →
      ¬ FullBad L → price e L < 1 → FiatShamir.jointPotential L < 1 →
      μI_inner4 L < 1 → (Trial.verify vk c π).runLog L = some true →
      ∃ w, extractor outside c π L = some w ∧ R c w) :
    KS R (Trial.verify vk) (extractor outside) ((2 : ℝ≥0)⁻¹ ^ 128) qVlvm := by
  refine variable_ks (load_budget small) (unifiedLaw e) (queries vk) ?_
  intro L c π hl ho hs ok
  obtain ⟨clean,both,inner⟩ := Machine.joint_small hs
  unfold FiatShamir.combined at both
  exact recover L c π hl ho clean (lt_of_le_of_lt le_self_add both)
    (lt_of_le_of_lt le_add_self both) inner ok
end
end Packed674.Columns14.JointDomain
#print axioms Packed674.Columns14.JointDomain.secure
#print axioms Packed674.Columns14.JointDomain.choose
'''
    (out/'JointUnified.lean').write_text(src)

    # The first table needs five words per group, beyond the old 2^24 stride.
    s=(d/'PackedDomainLog.lean').read_text()
    s='import JointDomain\nimport PackedBundle0316\n'+s[s.index('namespace Lvm6.Balanced.DomainLog'):]
    s=s.replace('Balanced.DomainLog','Balanced.JointScan').replace('2^24','2^25').replace('2^21','2^22')
    s=s.replace('The final level has half as many groups as the other two.', 'Each group covers four trial coordinates.').replace('if l < 2 then 2^22 else 2^20','if l = 0 then 3801088 else if l = 1 then 950272 else 688128').replace('by unfold groups; split <;> decide','by unfold groups; split_ifs <;> decide')
    b=(d/'PackedBundle0316.lean').read_text()
    s+='''

namespace Packed674.Layer
open RecursionFast Lvm6.Balanced Lvm6.Balanced.JointScan
open Packed674.Columns14.Trial (sites)

theorem trial_groups (l : Layer) : 4 * groups l.idx = sites l := by cases l <;> decide

'''
    s+=b[b.index('theorem extract_point'):b.index('end Packed674.Layer')].replace('extract_point','extract_trial_point').replace('l.count','sites l').replace('[count,groups','[sites,groups').replace('DomainLog.point','JointScan.point').replace('  cases log.find?', '  change _ = (log.find? (fun e => decide (e.1 = request l.idx (j/4)))).bind _\n  cases log.find?')
    s+='''end Packed674.Layer
namespace Packed674.Columns14.Trial
open Lvm.X Lvm6.Balanced.JointScan
'''
    s+=b[b.index('theorem scans (t'):b.index('-- Conditional on the original')]
    s+='''end Packed674.Columns14.Trial
#print axioms Packed674.Layer.extract_trial_point
#print axioms Packed674.Columns14.Trial.scans
'''
    s+='''

namespace Lvm6.Balanced.TrialRows
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB Rows
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
'''
    s+=clip('PackedBundle0320','variable {l : Fin 3} (x : Fin (domainSize l)','end Lvm6.Balanced.Rows')
    s+=clip('PackedBundle0320','def cursor : Nat := 195','end ScopePackedCollect').replace('Lvm6.Balanced.Rows','Lvm6.Balanced.TrialRows').replace('namespace Lvm6.Balanced.TrialRows\n','namespace Lvm6.Balanced.TrialRows\nopen Rows\n')
    s+='''namespace Lvm6.Balanced.TrialRows
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB Rows
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
'''
    s+=clip('PackedBundle0331','theorem collect_static','-- The scanner uses')
    s+=clip('PackedBundle0320','def addresses (l : Fin 3)','end Lvm6.Balanced.Rows').replace('DomainLog.','JointScan.').replace('2^23','2^24').replace('2^21','2^22')
    s=s.replace('domainSize l','Packed674.Columns14.JointPrice.points l')
    s+='''end Lvm6.Balanced.TrialRows
#print axioms Lvm6.Balanced.TrialRows.coord_sem
#print axioms Lvm6.Balanced.TrialRows.collect_run
#print axioms Lvm6.Balanced.TrialRows.collect_static
'''
    (out/'JointScan.lean').write_text(s)

    # Reuse the checked instruction bounds with trial heap depths and slot bases.
    def part(k,a,b):
        return clip(f'PackedBundle{k:04d}',a,b)
    src='''import JointScan
import JointMachine
namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Lvm6 Lvm6.Balanced
open Lvm6.Balanced.Rows (cursor)
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
def trialTag (l : Layer) (i : Nat) : UInt8 :=
  ((if i ≥ Columns14.Trial.sites l then 224 else 240) + (32 - Columns14.Trial.width l i)).toUInt8
'''
    src+=part(318,'def walk (l : Layer)','variable {c : Digest}')
    src+=part(318,'def path (l : Layer)','theorem fetch_wa')
    src+=part(318,'theorem walk_static (l : Layer)','theorem leaf_tag')
    src+=part(331,'def prepare (l : Layer)','theorem prepare_sem')
    src+=part(331,'def routedRead (l : Layer)','\n\n')+'\n\n'
    src+=part(331,'theorem path_frame (l : Layer)','end Packed674.Layer')
    src+=part(331,'def batch (l : Layer)','theorem recall_static')
    src+=part(331,'theorem batch_static (l : Layer)','theorem recall_sem')
    src+='''
end Packed674.Layer
namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced RowFold Layer Adaptive.DensePruning
open Lvm6.Balanced.Rows (cursor)
open scoped NNReal Classical
set_option maxRecDepth 15000
set_option maxHeartbeats 1200000
'''
    src+=part(333,'def locate (k : Fin 3)','def logical : XIR')
    src+=part(333,'def probePrefix (k : Fin 3)','theorem prime_static')
    src+=part(333,'theorem locate_static (k : Fin 3)','variable {c : Digest}')
    src+=part(331,'def load (probe restore','end Packed674.Machine')
    src+=part(333,'def probe (k : Fin 3)','theorem pull_frame')
    src+=part(333,'theorem probe_static (k : Fin 3)','end Packed674.Machine')
    src+=part(318,'theorem scan_and_decode_budget','end Packed674.Recovery').replace(':= scans t',':= Columns14.Trial.scans t')
    src+=part(318,'def level (i : Fin 3)','structure SafeStage')
    src+=part(318,'theorem level_safe (i','theorem no_outputs')
    src+=part(318,'theorem level_outputs (i','end Packed674.Machine').replace('Recovery.scan_and_decode_budget','scan_and_decode_budget')
    src+=part(318,'def indexed (loadRows','end Packed674.Machine')
    src+=part(345,'theorem indexed_resources','end Packed674.Machine')
    src+='''
end Packed674.Machine
namespace Packed674.Columns14.Tagged
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Packed674.Machine Lvm6.Balanced Layer Adaptive.DensePruning BEEP LeanVM.Parameters
open Lvm6.Whir LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open Lvm6.Subfield32.Fast PackedTable Table Cascade
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
'''
    src+=clip('../rs-guess/JointMachine','def terminal : XIR :=','end Packed674.Columns14.Tagged')
    src=src.replace('l.nodeTag','l.trialTag').replace('l.height','(Columns14.Trial.depth l)').replace('l.deep','(Columns14.Trial.deep l)').replace('l.count','(Columns14.Trial.sites l)').replace('≤ 23 :=','≤ 24 :=')
    src=src.replace('Rows.coordinate','TrialRows.coordinate').replace('Rows.coord_static','TrialRows.coord_static').replace('Rows.addresses','TrialRows.addresses').replace('Rows.collect','TrialRows.collect').replace('DomainLog.scan','JointScan.scan').replace('domainSize','Columns14.JointPrice.points')
    names='walk path readRow walk_static path_static row_static prepare route prepare_static routedRead path_frame routed_static batch batch_static locate locate_static probePrefix prefix_static load work load_static probe probe_static ingest ingest_static scan_and_decode_budget level pipeline level_safe level_outputs pipeline_resources indexed indexed_resources probe_resources terminal resources computes terminal_size program_size'.split()
    src=re.sub(r'\b('+'|'.join(names)+r')\b',lambda m:'trial_'+m[0],src)
    src=src.replace('Machine.trial_computes','Machine.computes').replace('Machine.trial_program_size','Machine.program_size')
    for a,b in [(20515,21515),(20544,21544),(20500,21500),(20530,21530),(22951,23951),(20636,21636),(43628,45628),(185000,193000),(185030,193030),(185200,193200),(185215,193215),(187451,195451),(187503,195503),(622408,616408),(250000000000000,238000000000000)]:
        src=src.replace(str(a),str(b))
    src=src.replace('sizeIR trial_terminal ≤ 487841 := by decide +kernel',
                    'sizeIR trial_terminal = 471234 := by decide +kernel')
    src=src.replace('Machine.program_size trial_terminal trial_terminal_size',
                    'Machine.program_size trial_terminal (by rw [trial_terminal_size]; decide)')
    src+='''
theorem trial_program_words :
    (Unified.Machine.machine trial_terminal).body.size = 1031969 := by
  rw [Unified.Machine.program_words, trial_terminal_size]
end Packed674.Columns14.Tagged
#print axioms Packed674.Columns14.Tagged.trial_computes
#print axioms Packed674.Columns14.Tagged.trial_program_size
'''
    (out/'JointPipeline.lean').write_text(src)

    # Index, path, probe, and row decoder correctness for the trial heap.
    src='''import JointPipeline
import Batteries.Tactic.OpenPrivate
open private Packed674.Layer.mchgHdr5Parts_toQ_append from PackedIndexKeys
namespace Packed674.JointBinding
open RecursionFast
'''
    src+=part(301,'theorem Linked.positive','end Packed674.Layer')
    src+='''
end Packed674.JointBinding
namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Lvm6.Params17BS
open Lvm.FS (Bytes toQ)
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
variable {c : Digest} {π : Proof} {L : Log}
'''
    src+=part(301,'theorem merkleSize (l','def sortLeaf')
    src+=part(301,'theorem leaf_range (l','def width (l')
    src+=part(301,'theorem sibling_width','theorem Linked.positive')
    src+=part(301,'def Opened (l','end Packed674.Layer')
    src+=clip('PackedIndexKeys','theorem node_range','end Packed674.Layer')
    for label in ['theorem tape_answer','theorem lookup_present','theorem key_match','def Competing','theorem address_sem','theorem seek_exact','theorem fetch_exact']:
        src+=part(303,label,'end Packed674.Layer')
    src+=part(318,'def Clear (l','theorem frozen_entry')
    src+=part(318,'theorem inner_tag','theorem child_log')
    src+=part(318,'theorem node_raw','end Packed674.Layer')
    src+=part(318,'theorem walk_sem {c : Digest}','end Packed674.Layer')
    src+=part(318,'theorem leaf_tag','variable {c : Digest}')
    src+=part(318,'theorem path_sem (l : Layer)','end Packed674.Layer')
    src+=part(320,'structure Reads (l : Layer)','theorem path_split')
    src+=part(320,'theorem read_row_sem {c','end Packed674.Layer')
    src+='''open Lvm6 Lvm6.Balanced
open Lvm6.Balanced.Rows (cursor)
'''
    src+=part(331,'theorem prepare_sem (l : Layer)','end Packed674.Layer')
    src+=part(331,'theorem prepared (l : Layer)','def routedRead')
    src+=part(331,'theorem routed_sem (l : Layer)','theorem path_frame')
    src+=part(331,'structure BatchInput','structure BatchState')
    src+=part(331,'variable {l : Layer} {k : Fin 3} {r : Reader','-- Keep the separator')
    src+=part(331,'theorem batch_decode','end Packed674.Layer')
    src+=part(318,'def Missing (l : Layer)','theorem fetch_zero')
    src+=part(320,'def Matches (l : Layer)','end Packed674.Layer')
    src+=part(320,'def prefixWalk (l : Layer)','end Packed674.Layer')
    src+=part(320,'theorem path_split (l : Layer)','attribute [local irreducible] path copyRow')
    src+='''
end Packed674.Layer
namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced RowFold Adaptive.DensePruning LeanVM.Parameters Polynomial Layer
open Lvm6.Balanced.Rows (cursor)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
variable {c : Digest} {π : Proof} {L : Log} {k : Fin 3} {r : Reader c π L} {root : Digest} {M N : Mem} {cs : Array (FE2 × FE2)} {P : E2[X]}
'''
    src+=part(333,'theorem locate_reads','theorem logical_sem')
    src+=part(333,'theorem prefix_sem (k : Fin 3)','end Packed674.Machine')
    src+=part(333,'noncomputable def accepts (visible','end Packed674.Machine')
    src=src.replace('Position k','Columns14.JointDomain.Position k').replace('DomainLog.','JointScan.').replace('2^23','2^24')
    for fn in ['coordinate','addresses','coord_sem','ProbeOk']:
        src=src.replace('Rows.'+fn, 'TrialRows.'+fn)
    src=src.replace('exact mchgHdr5Parts_toQ_append','exact Packed674.Layer.mchgHdr5Parts_toQ_append')
    src=src.replace('8388608','16777216').replace('l.Linked','JointBinding.Linked l').replace('    Linked l root L (l.leaf','    JointBinding.Linked l root L (l.leaf')
    for a,b in [('count','sites'),('height','depth'),('leaf','leaf'),('deep','deep'),('width','width'),('header','header'),('pair','pair')]:
        src=src.replace('l.'+a+' ', '(Columns14.Trial.'+b+' l) ') if a in ('count','height','deep') else src
        src=re.sub(r'\bl\.'+a+r'\b', '(Columns14.Trial.'+b+' l)',src)
        src=re.sub(r'(?<![.\w])'+a+r'\b','Columns14.Trial.'+b,src)
    src=src.replace('nodeTag','trialTag')
    names='merkleSize leaf_range sibling_width Opened node_range index_parts index_keys leaf_depth tape_answer tape_keys lookup_present key_match Competing lookup_exact address_sem seek_exact fetch_exact Clear inner_tag node_raw node_step walk_sem leaf_tag path_sem path walk Reads reads_of_opened read_row_sem readRow walk_static path_static prepare_sem prepared routed_sem prepare prepare_static route_sem route routedRead BatchInput batch_step batch_sem batch_decode batch routed_static Missing fetch_missing Matches matching_size keyMatch firstKey matches_iff firstKey_hit firstKey_miss seek_match fetch_split prefixWalk prefixRow walk_split path_split locate_reads locate locate_static prefix_sem probePrefix prefix_static accepts Coverage scan_point probe_ok probe probe_static'.split()
    src=re.sub(r'\b('+'|'.join(names)+r')\b',lambda m:'trial_'+m[0],src)
    src+='''end Packed674.Machine
#print axioms Packed674.Layer.trial_path_sem
#print axioms Packed674.Layer.trial_batch_decode
#print axioms Packed674.Machine.trial_probe_ok
'''
    (out/'JointPath.lean').write_text(src)

    # Select distinct visible coordinates and decode each shortened layer.
    src='''import JointPath
import ColumnLayers
namespace Lvm6.Balanced.TrialRows
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB Adaptive.DensePruning Finset Rows
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
noncomputable section
'''
    src+=part(331,'theorem selected {l : Fin 3}', 'end Lvm6.Balanced.Rows')
    src+='''
end
end Lvm6.Balanced.TrialRows
namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
variable {c : Digest} {π : Proof} {L : Log} {k : Fin 3} {r : Reader c π L} {root : Digest}
'''
    src+=part(331,'theorem select_batch (k : Fin 3)','end Packed674.Machine')
    src+=part(335,'def readable (k : Fin 3)','theorem raw_eq (s : St)')
    src+=part(343,'def sites (k : Fin 3)','theorem sites_opened')
    src+=part(353,'def Points (k : Fin 3)','structure Carry')
    src+=part(354,'def decodeLayer (k : Fin 3)', '\n\n')
    src+='''
end
end Packed674.Machine
'''
    src+=clip('ColumnLayers','/-! ## Decode','end Packed674.Columns14.Input')+'end Packed674.Columns14.Input\nend\n'
    src=src.replace('Position l','Packed674.Columns14.JointDomain.Position l').replace('domainSize l','Packed674.Columns14.JointPrice.points l').replace('Position k','Packed674.Columns14.JointDomain.Position k').replace('DomainLog.','JointScan.').replace('(tree k).count','Columns14.Trial.sites (tree k)').replace('Matches','TrialMatches')
    for a in ['selected','collect','ProbeOk','SafeProbe']:
        src=src.replace('Rows.'+a,'TrialRows.'+a)
    names='select_batch load probe Reads BatchInput batch readable rawRow raw_reads present coverage sites sites_hit sites_hidden Points decodeLayer locate_miss path_split prefixRow prepared route_sem prepare_static leaf_depth locate Coverage accepts probe_ok probe_static batch_decode'.split()
    src=re.sub(r'\b('+'|'.join(names)+r')\b',lambda m:'trial_'+m[0],src)
    src=src.replace('Trial.trial_sites','Trial.sites')
    src+='#print axioms Packed674.Columns14.Input.TrialMatches.decode\n'
    (out/'JointLayer.lean').write_text(src)

    # Preserve remaining scan regions and challenge data across layers.
    src='''import JointLayer
import Batteries.Tactic.OpenPrivate
open private Lvm6.Balanced.JointScan.init_loop from JointScan
open private Lvm6.Balanced.JointScan.run_loop from JointScan
'''
    src+=part(338,'namespace Lvm6.Balanced.DomainLog\nopen RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB Lvm6.X Lvm6.CombinedCert\nset_option autoImplicit false\nset_option maxHeartbeats 450000\nset_option maxRecDepth 7000\n\ndef AwayFrom','end ScopePackedExtScanFrame')
    src+=part(335,'section ScopePackedScanLive','section ScopePackedExtPasses')
    src+=part(353,'namespace Packed674.Machine.Cascade\nopen RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert\nopen Lvm6.Balanced RowFold Adaptive.DensePruning Layer DomainLog\nopen LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir\nset_option autoImplicit false\nset_option maxHeartbeats 550000\nset_option maxRecDepth 7000\n\nvariable {c : Digest} {π : Proof} {L : Log} {r : Reader c π L} {e : BEEP.Execution}\n  {M N : Mem} {n m : Nat} {k : Fin 3}\n\n-- n unread','def Points (k : Fin 3)')
    src+=part(353,'structure Carry (n m : Nat)','end Packed674.Machine.Cascade')
    src+=part(353,'theorem InitFrame.points','theorem across_chain')
    src+=part(354,'structure Start (k : Fin 3)','structure Loaded (k : Fin 3)')
    src+=part(354,'theorem scan_layer (k : Fin 3)','theorem read_layer')
    src+='end Packed674.Machine.Cascade\n'
    src=src.replace('DomainLog','JointScan').replace('2^24','2^25').replace('2^23','2^24').replace('Position k','Packed674.Columns14.JointDomain.Position k').replace('(tree k).count','Columns14.Trial.sites (tree k)').replace('Layer.extract_point','Layer.extract_trial_point').replace('fin_cases k <;> simp [domainSize,groups] at * <;> omega','rw [← hi]; have := Layer.trial_groups (tree k); omega')
    names='scan_exact Held Fixed Clear Carry Points Start scan_layer'.split()
    src=re.sub(r'\b('+'|'.join(names)+r')\b',lambda m:'trial_'+m[0],src).replace('InitFrame.points','InitFrame.trial_points')
    src+='#print axioms Packed674.Machine.Cascade.trial_scan_layer\n'
    (out/'JointCarry.lean').write_text(src)

    # Execute the three tagged layers from a fresh machine tape.
    src='''import JointCarry
section
'''
    src+=clip('ColumnLayers','namespace Packed674.Columns14.Input\nopen RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm.FS','def blocks (e : BEEP.Execution)')
    src+=clip('ColumnLayers','def Captured (π : Proof)','end Packed674.Columns14.Input')
    src+='end Packed674.Columns14.Input\nend\n'
    src+=clip('ColumnLayers','/-! ## Layers -/','def body14')
    src+=clip('ColumnLayers','def beforeEmit : XIR','theorem terminal_eq_of_seq')
    src+=clip('ColumnLayers','def body14','end Packed674.Columns14.Input')+'end Packed674.Columns14.Input\nend\n'
    src=src.replace('DomainLog','JointScan').replace('Transcript.','JointChain.').replace('(virtual14 π)','(JointPrefix.virtual14 π)').replace('JointChain.Captured','JointChain.HistoryPlaceholder').replace('Position k','JointDomain.Position k').replace('Position 2','JointDomain.Position 2').replace('HighBytes k π p','PolyLog.Source k π L p').replace('RootBytes k','JointInput.RootBytes k').replace('f.points ','f.trial_points ').replace('Machine.level','Machine.trial_level').replace('stageInputs_sem','Tagged.stageInputs_sem').replace('stageInputs ','Tagged.stageInputs ').replace('prepareInputs','Tagged.prepareInputs')
    names='Held Carry Points Start scan_exact scan_layer decodeLayer ingest load'.split()
    src=re.sub(r'\b('+'|'.join(names)+r')\b',lambda m:'trial_'+m[0],src)
    names='Matches Loaded14 read14 Captured init14 init14_sem init14_scan body14 next14 layers14 beforeEmit beforeEmit_layers beforeEmit_layers_of_seq LayerFacts last14 early14 Facts'.split()
    src=re.sub(r'\b('+'|'.join(names)+r')\b',lambda m:'Trial'+m[0][0].upper()+m[0][1:],src).replace('JointChain.HistoryPlaceholder','JointChain.Captured')
    src=src.replace('df.trial_points ', 'Machine.Cascade.InitFrame.trial_points df ').replace('f.trial_points ', 'Machine.Cascade.InitFrame.trial_points f ').replace('highCount k','JointInput.highCount k')
    src+='#print axioms Packed674.Columns14.Input.TrialFacts.run\n'
    (out/'JointRun.lean').write_text(src)

    # Use the guarded trial reader in the real recursive dispatch and prove the other branches.
    src='''import JointRun
import JointUnified
import Batteries.Tactic.OpenPrivate
'''
    src+=clip('ColumnSubmission','/-! ## Submission -/','/-! ## Intermediate -/')
    src+=clip('ColumnSubmission','/-! ## Intermediate -/','end Packed674.Columns14')+'end Packed674.Columns14\nend\n'
    src=src.replace('namespace Packed674.Columns14\n','namespace Packed674.Columns14.TrialEntry\n').replace('end Packed674.Columns14\n','end Packed674.Columns14.TrialEntry\n')
    src=src.replace('verifyFast14','Trial.verify').replace('queriesFast14 H k d p','JointDomain.queries k H d p').replace('Accepted L vk c pi fastCheck','(Trial.verify vk c pi).runLog L = some true').replace('fast_accepted ok','ok')
    src=src.replace('Input.terminal','Tagged.trial_terminal').replace('Input.resources','Tagged.trial_resources').replace('Unified.Machine.program_size Tagged.trial_terminal Tagged.trial_resources.2','Tagged.trial_program_size')
    layout='''
def sameSlices (pi logical : Proof) : Bool :=
  (List.finRange 3).all fun k =>
    pi.extract (JointInput.rootOffset k) (JointInput.rootOffset k+32) == logical.extract (JointInput.rootOffset k) (JointInput.rootOffset k+32) &&
    (k == 2 || pi.extract (JointInput.highOffset k) (JointInput.highOffset k+64) == logical.extract (JointInput.highOffset k) (JointInput.highOffset k+64))

def layout (pi : Proof) : Bool :=
  if pi.size < 19638 then false else
  match Trial.unpack pi with
  | none => false
  | some logical =>
    match Front.expand logical with
    | none => false
    | some front => (JointPrefix.replayPrefix pi == Machine.Chain.virtualPrefix logical front) && sameSlices pi logical

theorem layout_spec {pi logical front : Proof} (ok : layout pi = true)
    (u : Trial.unpack pi = some logical) (f : Front.expand logical = some front) :
    19638 ≤ pi.size ∧ JointPrefix.replayPrefix pi = Machine.Chain.virtualPrefix logical front ∧ sameSlices pi logical = true := by
  simp [layout,u,f] at ok
  exact ok

'''
    src=src.replace('/-- Only tag 3',layout+'/-- Only tag 3')
    src=src.replace('hdrKey6BC pi = vk then','hdrKey6BC pi = vk ∧ layout pi = true then').replace('hdrKey6BC pi = vk ∧ (Trial.verify','hdrKey6BC pi = vk ∧ layout pi = true ∧ (Trial.verify').replace('guard.2.2,ok','guard.2.2.1,guard.2.2.2,ok').replace('V.flagB = true → (Trial.verify','V.flagB = true → layout pi = true → (Trial.verify').replace('flag,pos,key,accepted','flag,pos,key,layoutOk,accepted').replace('hs hb flag accepted','hs hb flag layoutOk accepted')
    src=src.replace('law : MaskLaw f','law : JointDomain.MaskLaw f').replace('exact variable_ks','exact JointDomain.variable_ks')
    src+='#print axioms Packed674.Columns14.TrialEntry.intermediate\n#print axioms Packed674.Columns14.TrialEntry.certificate_of_recovery\n'
    (out/'JointEntry.lean').write_text(src)

    # Connect row facts to child checks, witness emission, and the declared contract.
    src='''import JointEntry
namespace Packed674.Columns14.TrialEntry
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Lvm6.Subfield32.Fast LeanVM.Parameters Lvm6.UnifiedPot
open Machine Unified.Terminal Unified.Emit Lvm.Bip Lvm.FS Lvm6.Inner4Ary.Whir4Ext
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000
set_option linter.constructorNameAsVariable false
attribute [local irreducible] JointDomain.price JointDomain.plans JointDomain.keys
attribute [local irreducible] packet semXIR decodeWit Tagged.trial_terminal Install.finish
'''
    src+=clip('ColumnLayers','theorem child_route','namespace Input').replace('Input.terminal','Tagged.trial_terminal')
    src+=clip('ColumnLayers','theorem terminal_eq_of_seq','end Input').replace('beforeEmit','Input.TrialBeforeEmit')
    src=src.replace('run terminal','run Tagged.trial_terminal').replace('I terminal','I Tagged.trial_terminal').replace('[terminal,indexed,pipeline,','[Tagged.trial_terminal,trial_indexed,trial_pipeline,')
    src+='''
attribute [local irreducible] liveOk liveLay Compact.eval Compact.capture Front.expand Trial.unpack Trial.verify

theorem live {L : Log} {vk c : Digest} {pi : Proof}
    (ok : (Trial.verify vk c pi).runLog L = some true) : liveOk = true := by
  obtain ⟨_,logical,_,run⟩ := Trial.unpacked ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,rest⟩ := Trial.start_ok run
  obtain ⟨_,_,_,_,_,_,_,_,active,_⟩ := Trial.after_seed liveOk (Compact.capture Compact.eval) rest
  exact active

def RowsRecovered (e : JointDomain.Events) (vk : Digest) : Prop :=
  ∀ L c pi, L.length ≤ logCap → ¬ (BadOff L ∨ JointLate.Bad L) → ¬ FullBad L →
    JointDomain.price e L < 1 → isS pi = true → Cert.isB pi = true → V.flagB = true →
    layout pi = true → (Trial.verify vk c pi).runLog L = some true →
    ∀ logical front, Trial.unpack pi = some logical → Front.expand logical = some front →
    ∃ b T₀ T₁ T₂, Input.TrialFacts pi L b T₀ T₁ T₂ ∧
      Grid.Compact.good Compact.columns liveLay (hdrView P17B (hdrBytesB front))
        (recover (extend (extract T₀)))

theorem finish {e : JointDomain.Events} {vk : Digest} (rows : RowsRecovered e vk) :
    Finish (fun L => BadOff L ∨ JointLate.Bad L) (JointDomain.price e) vk := by
  intro L c pi cap no clean budget signed tagged flag valid ok
  obtain ⟨_,logical,front,a,st,u,initial,last,r,eq,t,unpack,expand,hdr,first,_⟩ :=
    Trial.accepted_opening ok
  obtain ⟨len,_⟩ := layout_spec valid unpack expand
  obtain ⟨b,T₀,T₁,T₂,facts,good⟩ :=
    rows L c pi cap no clean budget signed tagged flag valid ok logical front unpack expand
  obtain ⟨_,base,aliasesOK,_⟩ := live_sound (live ok)
  simp only [V.flagB, Bool.and_eq_true] at flag
  obtain ⟨⟨⟨⟨⟨⟨gs,ks⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := flag
  obtain ⟨h,checked⟩ := grid_checked (expanded_header expand hdr) gs ks base aliasesOK good
  refine ⟨_,checked_rel checked,?_⟩
  intro dom
  exact finish_prefix Input.TrialBeforeEmit Tagged.trial_terminal prefix_quiet terminal_eq
    (extractorInput c pi L) T₀ facts.first.degree checked (facts.run len (List.length_pos_of_mem first) clean dom)

theorem certificate_of_rows (e : JointDomain.Events) (rows : ∀ vk, RowsRecovered e vk) :
    CertificateR XB.declared6B submission := by
  refine certificate_of_recovery (load_budget JointDomain.small) (JointDomain.unifiedLaw e)
    (fun vk => intermediate vk) ?_
  intro vk L c pi cap clean valid budget
  unfold FiatShamir.combined at budget
  exact finish (rows vk) L c pi cap clean valid (lt_of_le_of_lt le_self_add budget)

end Packed674.Columns14.TrialEntry
#print axioms Packed674.Columns14.TrialEntry.certificate_of_rows
'''
    (out/'JointFinish.lean').write_text(src)

    # Account for hidden coordinates after adaptive polynomial selection.
    src='''import JointFinish
namespace Packed674.Columns14.JointDomain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Balanced
open Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open Table Layer
open Machine (tree trial_sites row_agreement_bound)
open Packed674.Machine
open LatePoint (Coordinate)
open PackedTable (overlay overlay_apply)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
namespace HiddenCount
'''
    src+=part(343,'theorem tail (k : Fin 3) (S : Position k','end\nend Packed674.Machine.HiddenCount')
    src+=part(344,'abbrev Domain := Assignment keys','end HiddenCount')+'end HiddenCount\n'
    src+="attribute [local irreducible] keys projected coordinates Table.complete\n"
    src+=part(344,'theorem hidden_coordinate (k : Fin 3)','end\nend Packed674.Machine')
    src=src.replace("  intro u hu\n  refine mem_filter","  intro u hu\n  unfold hiddenBad at hu\n  refine mem_filter").replace("  let row (i : Position k) := ((tree k).prefixRow","  let row (i : Position k) := ((tree k).trial_prefixRow")
    src+=part(344,'open HiddenCount (Domain)\n\ndef hiddenAdaptiveBad','end\nend Packed674.Machine')
    src=src.replace("  · intro u hu v\n    obtain", "  · intro u hu v\n    unfold hiddenAdaptiveBad at hu\n    obtain")
    src+=part(362,'def HiddenOK (k : Fin 3)','structure Openings').replace('(b : Block)','(b : BEEP.Block)')
    src+=part(362,'theorem layer_hidden_count (k : Fin 3)','\n\n')
    src=src.replace("    intro u hu\n    exact mem_filter.mpr", "    intro u hu\n    unfold hiddenAdaptiveBad hiddenBad\n    exact mem_filter.mpr")
    src+='\n'+clip('ColumnCandidates','set_option exponentiation.threshold 600 in\ntheorem three_loss','def AllVisible')
    src=src.replace('2^17','2^16').replace('2^23','2^24').replace('PackedTable.projected','projected').replace('completion_count S','Machine.HiddenCount.completion_count S').replace('sites k pre','trial_sites k pre').replace('Packet.three_failures','Machine.Packet.three_failures')
    src=src.replace('HiddenCount','TrialHiddenCount').replace('Machine.TrialHiddenCount.completion_count','Machine.HiddenCount.completion_count')
    src+='''
structure Visibility (L : Log) (k : Fin 3) where
  pre : Log
  root : Digest
  block : BEEP.Block
  poly : Assignment keys → E2[X]
  count : block.challenges.size = 4
  degree : ∀ u, 4 < (poly u).natDegree ∧ (poly u).natDegree ≤ Recovery.degree k
  stable : ∀ u v, (∀ l : Fin 3, l ≠ k → coordinates (Table.complete L u) l =
    coordinates (Table.complete L v) l) → poly u = poly v

def Visibility.visible {L : Log} {k : Fin 3} (a : Visibility L k) (u : Assignment keys) :=
  HiddenOK k a.pre L a.root (Table.complete L u) a.block (a.poly u)

open JointBinding JointLedger
theorem choose_visible {e : Events} {L : Log} (ne : L ≠ []) (budget : price e L < 1)
    (a : ∀ k, Visibility L k) :
    JointLedger.bindingCost JointBinding.retro L < 1 ∧ ∃ u : Assignment keys,
      (∀ k, (a k).visible u) ∧
      (∀ i, (Future.book (plans e (Table.complete L u) i) L).failed = false) ∧
      Good (Table.complete L u) := by
  let W := fun u => ∀ k, (a k).visible u
  have loss (k : Fin 3) :
      (univ.filter fun u => ¬(a k).visible u).card * 2^528 ≤ Fintype.card (Assignment keys) :=
    layer_hidden_count k _ _ _ _ _ (a k).count (a k).degree (a k).stable
  have bound := three_loss _ _ _ W (loss 0) (loss 1) (loss 2)
    (fun u x y z k => by fin_cases k; exact x; exact y; exact z)
  obtain ⟨cost,u,mem,paid,good⟩ := choose (e := e) ne budget _ bound
  simp only [mem_filter,mem_univ,true_and,not_not] at mem
  exact ⟨cost,u,mem,paid,good⟩
end
end Packed674.Columns14.JointDomain
#print axioms Packed674.Columns14.JointDomain.choose_visible
'''
    (out/'JointHidden.lean').write_text(src)

    # Derive the four-error decoder hypothesis from the trial agreement threshold.
    src='''import JointHidden
'''
    chart=part(333,'section ScopePackedChartList','-- The marked event is uniform')
    chart+=part(335,'def representative (R : Finset (Position k))','theorem folded_agreement')
    chart+='end TrialCharts\nend\nend Packed674.Machine\nend ScopePackedChartList\n'
    chart=chart.replace('namespace Charts\n','namespace TrialCharts\nopen Charts\n').replace('Position k','Fin (Columns14.JointPrice.points k)')
    src+=chart
    src+=clip('ColumnCandidates','/-! ## Pull -/','/-! ## Visible -/')
    src=src.replace('Position k','JointDomain.Position k').replace('sites k pre','trial_sites k pre').replace('.prefixRow ','.trial_prefixRow ').replace('Matches k','TrialMatches k').replace('folded_at','trial_folded_at').replace('rowData','trialRowData')
    src=src.replace('    (enough : Rows.quota k + 15 + Future.slack (tree k) ≤ (trial_sites k pre root x cs P).card)\n','').replace('{d threshold : Nat}','{d : Nat}')
    src=src.replace('matches_of_pulls','trial_matches_of_pulls').replace('Charts.representative','TrialCharts.representative').replace('Charts.retained','TrialCharts.retained').replace('Charts.at_index','TrialCharts.at_index').replace('Charts.index_rep','TrialCharts.index_rep')
    i=src.index('theorem trial_matches_of_pulls')
    src=src[:i]+src[i:].replace('threshold +','JointPrice.agree k +').replace('R _ threshold large','R _ (JointPrice.agree k) large').replace('  refine ⟨deg,pts,hr,enough,hidden,?_⟩','''  have enough := le_trans (show Rows.quota k + 15 + Future.slack (tree k) ≤
      JointPrice.agree k + 21 by fin_cases k <;> decide) large
  refine ⟨deg,pts,hr,enough,hidden,?_⟩''')
    src+='#print axioms Packed674.Columns14.Input.trial_matches_of_pulls\n'
    (out/'JointPulls.lean').write_text(src)

    # Bound the shortened candidate sets, probe collisions, and joint challenge windows.
    src='''import JointPulls
import ColumnCandidates
import Batteries.Tactic.OpenPrivate
open private Packed674.Columns14.JointDomain.event from JointDomain
namespace Packed674.Columns14.JointDomain.Seed
open RecursionFast Lvm Lvm6 Lvm6.Balanced Adaptive Adaptive.DensePruning
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open Machine BEEP ProbePath Layer Charts PackedTable Table
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 2048
attribute [local irreducible] JointDomain.keys JointDomain.projected
abbrev degree := JointPrice.degree
abbrev threshold := JointPrice.agree
abbrev capBits := JointPrice.bits
'''
    src+=clip('ColumnCandidates','theorem le_decoder (k : Fin 3)','  fin_cases k\n  · exact first_list')
    src=src.replace('Charts.index ','TrialCharts.index ').replace('section_exists x','TrialCharts.section_exists x').replace('← at_index','← TrialCharts.at_index').replace('    lists (Charts.domain','    ProbePath.lists (Charts.domain')
    src+='''
  have hm' : ¬ ∃ m ≤ 6, ∃ P : Fin (2^capBits k+1) ↪ Tup E2 m,
      ∃ W : Wd E2 (JointDomain.domainSize k) m, ∃ D : Finset (Position k),
      ∃ S : Fin (2^capBits k+1) → Finset (Position k),
        Set.InjOn (coordinates u k) ↑D ∧ ∀ t, DegLE (degree k) (P t) ∧ S t ⊆ D ∧
          (S t).card = threshold k ∧ ∀ i ∈ S t, ∀ b,
            (P t b).eval (embed (coordinates u k i)) = W b i := by
    have h := mt (Packed674.Columns14.JointDomain.event.choose_spec.2 (JointDomain.projected [] u)) good
    simp only [JointPrice.badProduct, JointPrice.exceptional, mem_union, mem_product,
      mem_univ, mem_filter, true_and, and_true, not_or] at h
    fin_cases k
    · exact h.1.1.1
    · exact h.1.2.1
    · exact h.2.1
  let x := coordinates u k
'''
    src+=clip('ColumnCandidates','  by_contra! h\n  obtain ⟨pick⟩','def threshold (k : Fin 3)').replace('Columns14Bound.Candidate 65','Fin (2^capBits k+1)').replace('apply hm\n','apply hm\'\n').replace('m,hm₆','m,hm')
    src+=clip('ColumnCandidates','variable (x : Position k → Word) (data : Position k → ByteArray)\ndef candidates','\nend\nend Packed674.Columns14.Seed')
    src+='\nvariable (x : Position k → Word) (data : Position k → ByteArray)\n'
    src+=part(339,'theorem dimensions (hr : ¬ Repeats 16 x)','theorem path_lists')
    src+=clip('ColumnCandidates','def Regular : Prop','theorem spare (k : Fin 3)')
    src+=clip('ColumnCandidates','theorem conflict_rate (hm : Regular x)','end\nend Packed674.Columns14.Seed')
    src=src.replace('Position k','JointDomain.Position k').replace('domainSize k','JointDomain.domainSize k').replace('JointDomain.JointDomain.','JointDomain.').replace('Assignment keys','Assignment JointDomain.keys').replace('coordinates ','JointDomain.coordinates ').replace('Domain.Good','JointDomain.Good').replace('listBits','capBits').replace('2^85','2^92').replace('(path k)','(JointPrice.probes k)').replace('(path_valid k)','(JointPrice.valid_probes k)').replace('(spare k)','(JointPrice.spare k)').replace('Wire.seedPrice (tree k)','JointPrice.seed k')
    src=src.replace('Charts.index ','TrialCharts.index ').replace('section_exists x','TrialCharts.section_exists x').replace('← at_index','← TrialCharts.at_index').replace('    lists (Charts.domain','    ProbePath.lists (Charts.domain')
    src+='''
end
end Packed674.Columns14.JointDomain.Seed
#print axioms Packed674.Columns14.JointDomain.Seed.joint_card
'''
    (out/'JointSeed.lean').write_text(src)

    # Generate JointFold for the shortened seed and fold schedule.
    src='''import JointSeed
'''
    src+=clip('ColumnRouting','/-! ## Forward -/','/-! ## SeedPlan -/')
    a=part(345,'def Block.Observed (b : Block)','def floor (k : Fin 3)').replace('Block.Observed','Observed')
    a+=part(345,'variable {k : Fin 3} (x : Position k → Word)\nabbrev LayerState','def next {m n : Nat}')
    a+=part(345,'def tail₂ (k : Fin 3)','def event₀ (s : LayerState')
    a+='''
def priceAt (k : Fin 3) (i : Nat) := (Trial.trialPrices (tree k))[i]?.getD 0

theorem prices (k : Fin 3) (i : Fin 4) :
    priceAt k i.val = JointPrice.cuts k i + 2 + (if i.val < 3 then JointPrice.seed k else 0) := by
  fin_cases k <;> fin_cases i <;> decide
'''
    a=a[a.index('def priceAt'):]+a[:a.index('def priceAt')]
    src=src.replace('def floor (k',a+'def floor (k')
    src=src.replace('structure Equations',part(352,'def pureData (k : Fin 3)','theorem pure_quota')+'structure Equations')
    src=src.replace('Packed674.Columns14.Seed','Packed674.Columns14.JointDomain.Seed').replace('Adaptive.DensePruning.Position l','JointDomain.Position l').replace('Position k','JointDomain.Position k').replace('BEEP.LayerState','LayerState').replace('Wire.priceAt (tree k)','priceAt k').replace('Wire.seedPrice (tree k)','JointPrice.seed k').replace('(cuts k','(JointPrice.cuts k').replace('= cuts k','= JointPrice.cuts k').replace('(path l)','(JointPrice.probes l)').replace('b.Observed L k','Observed b L k').replace('Input.folded_at','Input.trial_folded_at').replace('Input.Matches','Input.TrialMatches').replace('Input.matches_of_pulls','Input.trial_matches_of_pulls').replace('(size.trans large) hidden','hidden').replace('sites k pre','trial_sites k pre').replace('.prefixRow ','.trial_prefixRow ')
    src=src.replace('  exact (show (BEEP.endpoint x a b).weight (fun _ => P) = (BEEP.endpoint x a b).claim by rw [projected_eq,endpoint_claim,hw,hc,h.target])','  change BEEP.projected b a.weight P = b.claim a.claim\n  rw [hw,hc,h.target]')
    src=src.replace('def Observed (b : Block)','def Observed (b : BEEP.Block)').replace('target : projected b','target : BEEP.projected b')
    src+='#print axioms Packed674.Columns14.JointDomain.Seed.recover_rows\n'
    (out/'JointFold.lean').write_text(src)

    # Generate JointRoutes for the shortened seed and fold schedule.
    src='''import JointFold
'''
    src+=clip('ColumnRouting','/-! ## SeedPlan -/','/-! ## Routing -/')
    src=src.replace('open Machine\n','open Machine Lvm6.Balanced.Table\n').replace('set_option maxRecDepth 7000','set_option maxRecDepth 10000\nattribute [local irreducible] JointDomain.keys JointDomain.coordinates JointDomain.maskLimit')
    s=part(352,'def rowsBefore (L : Log)','def jointSeedTest')
    s+=part(345,'theorem mask_slot {u : Assignment keys}','end\nend Packed674.Machine')
    s+=part(348,'def chartAt (u : Assignment keys)','exact congrArg Subtype.val (f.injective ex.choose_spec)')+'exact congrArg Subtype.val (f.injective ex.choose_spec)\n\n'
    src=src.replace('variable {k : Fin 3} (x : Position k → Word) (hm',s+'variable {k : Fin 3} (x : Position k → Word) (hm')
    src=src.replace('Packed674.Columns14.Seed','Packed674.Columns14.JointDomain.Seed').replace('Position k','JointDomain.Position k').replace('Wire.seedPrice (tree k)','JointPrice.seed k').replace('priceAt (tree k)','priceAt k').replace('.prefixRow ','.trial_prefixRow ').replace('Assignment keys','Assignment JointDomain.keys').replace('coordinates u','JointDomain.coordinates u').replace('maskLimit u','JointDomain.maskLimit u').replace('exact choices_le','exact JointDomain.choices_le')
    src=src.replace('Charts.rows coordinates Wire.seedRoot','Charts.rows Wire.seedRoot')
    src=src.replace('def advanceFeed {m','abbrev Feed (m : Nat) := Log → ByteArray → Log → LayerState x m × List Packed674.Sample\ndef advanceFeed {m')
    src+='''
#print axioms Packed674.Columns14.JointDomain.Seed.planned_joint_seed
#print axioms Packed674.Columns14.JointDomain.Seed.rounds_assigned
'''
    (out/'JointRoutes.lean').write_text(src)

    # Generate JointPolicy for the shortened seed and fold schedule.
    src='''import JointRoutes
namespace Packed674.Columns14.JointDomain
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.Balanced Table Finset LeanVM.Parameters
open Machine (Test Future Charge Dispatch)
open Machine.Future (Draw follow)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
attribute [local irreducible] keys maskLimit coordinates
'''
    src+=part(343,'theorem follow_away {n : Nat}','theorem follow_mass')
    src=src.replace('exact fields_ok _ _ _','exact ⟨rfl,fun a => follow_away _ a⟩')
    src+='''
def OrdinaryTest (t : Test) := t.excess = 0 ∧ ∀ a, Away (t.run a)
theorem fields_ok {n : Nat} (price : Nat) (bad : Finset (Fin (n+1) → E2))
    (h : bad.card * 2^128 ≤ price * (2^128)^(n+1)) :
    OrdinaryTest (Test.fields price bad h) :=
  ⟨rfl,fun a => follow_away _ a⟩

theorem skip_ok : OrdinaryTest Test.skip := by
  refine ⟨rfl,fun a => ?_⟩
  rw [Test.skip]
  exact trivial
'''
    src+=clip('ColumnRouting','def seedAt : Fin 3','end Packed674.Columns14.Policy')
    src=src.replace('BEEP.Feed','Seed.Feed').replace('{t : Test // t.excess = 0}','{t : Test // t.excess = 0 ∧ ∀ a, Away (t.run a)}').replace('(Seed.jointSeedPlan u i pre q t).excess = 0','OrdinaryTest (Seed.jointSeedPlan u i pre q t)').replace('  · split <;> rfl\n  · rfl','  · split\n    · exact fields_ok _ _ _\n    · exact skip_ok\n  · exact skip_ok').replace('by fin_cases j <;> rfl','by fin_cases j <;> exact fields_ok _ _ _').replace('⟨Test.skip,rfl⟩','⟨Test.skip,skip_ok⟩')
    src=src.replace('exact fields_ok _ _ _','exact ⟨rfl,fun a => follow_away _ a⟩')
    src+='''
end Packed674.Columns14.JointDomain
#print axioms Packed674.Columns14.JointDomain.Route.seed
#print axioms Packed674.Columns14.JointDomain.Route.posts
'''
    (out/'JointPolicy.lean').write_text(src)

    # Charge exceptional paths to the actual ragged tree hit weights.
    src='''import JointPolicy
namespace Packed674.JointBinding
open RecursionFast Lvm.Bip Lvm6.Params17BS Layer Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
variable {l : Layer} {i p : Nat} {q : ByteArray} {L : Log} {a root : Digest}
'''
    src+=part(344,'def offset (i : Nat) := i - 2^i.log2','theorem node_width')
    src+=part(344,'theorem node_level (l : Layer)','\n\n')
    src+='\n'+part(344,'def Hit (l : Layer)','theorem hit_of_earlier')
    src+=part(345,'def slot (l : Layer) (p : Nat)','end\nend Packed674.Binding')
    src+=part(345,'theorem exceptions_le_truncHitWeight','end\nend Packed674.Binding')
    src=src.replace('l.leaf_range','trial_leaf_range l').replace('leaf_depth l','trial_leaf_depth l')
    for a,b in [('count','sites'),('deep','deep'),('leaf','leaf'),('height','depth')]:
        src=re.sub(r'\bl\.'+a+r'\b','(Columns14.Trial.'+b+' l)',src).replace('Layer.'+a,'Columns14.Trial.'+b)
    src+='''
end
end Packed674.JointBinding
#print axioms Packed674.JointBinding.exceptions_le_truncHitWeight
'''
    (out/'JointExceptions.lean').write_text(src)

    # Capture the paid trial seed and fold queries from successful reads.
    src='''import JointExceptions
import ColumnCoverage
namespace Packed674.BEEP.TrialProof
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Lvm6 Lvm6.Balanced Adaptive
open Machine Wire Machine.Future Columns14
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

variable {L : Log} {c t : Cursor}
'''
    src+=part(338,'theorem seed_run {l : Layer}','end Packed674.Wire')
    src+=part(339,'def priceAt (l : Layer)','end Packed674.Wire')
    src+=part(348,'theorem seed_capture {l : Layer}','end\nend Packed674.BEEP')
    src+=part(348,'theorem seed_size {l : Layer}','theorem evidence_count')
    src+=part(348,'theorem folds_count {l : Layer}','end\nend Packed674.BEEP')
    src+=part(346,'theorem capture {L : Log} {c t : Cursor} {k : Fin 3}','end\nend Packed674.BEEP')
    src+=part(349,'structure Seeded (L : Log)','structure Request where')
    src+=part(349,'variable {L : Log} {k : Fin 3} {s z : Wire.State}','theorem auth_of_run')
    src=src.replace('Wire.seed ','Trial.trialSeed ').replace('Wire.prices ','Trial.trialPrices ').replace('(prices l)','(Trial.trialPrices l)').replace('(seed l)','(Trial.trialSeed l)').replace('unfold seed at','unfold Trial.trialSeed at').replace('seedPrice ','Trial.seedPrice ').replace('folds ','Trial.trialFolds ').replace('b.Observed L k','JointDomain.Seed.Observed b L k').replace('(Trial.trialPrices l)[j]!','(Trial.trialPrices l)[j]?.getD 0')
    src=src.replace('  let l := Machine.tree k','  rw [show Trial.seedPrice (Machine.tree k) = JointPrice.seed k by fin_cases k <;> decide] at seen\n  let l := Machine.tree k')
    src+='''
end
end Packed674.BEEP.TrialProof
#print axioms Packed674.BEEP.TrialProof.folded_run
'''
    (out/'JointCapture.lean').write_text(src)

    # Recover authenticated ragged Merkle rows from the physical trial reader.
    src='''import JointCapture
namespace Packed674.Columns14.Trial
open RecursionFast Lvm Packed674.Wire
open Layer (Live sibling query_inv)
open JointBinding (Linked)
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
'''
    src+=part(301,'def Valid (l : Layer) (root : Digest)','theorem query_inv')
    src+=part(301,'theorem ascend_valid {buf : ByteArray}','def Opened (l : Layer)').replace('l.ascend','ascend l')
    src+=part(301,'inductive Evidence (l : Layer)','theorem bind_inv').replace('l.Opened','l.trial_Opened')
    src+='''
theorem read_trial_row {l : Layer} {cs : Array (FE2 × FE2)} {poly : Array FE2} {x : Nat}
    {c t : Cursor} {row : ByteArray}
    (h : (if l == .first then Reader.row14 c else readRow l cs poly x c) = some (row,t)) :
    readRow l cs poly x c = some (row,t) := by
  split at h
  · next he =>
    have : l = .first := beq_iff_eq.mp he
    subst l
    have hv : Layer.first.ValidRow row := Reader.row14_valid h
    simp [Reader.row14,guard] at h
    split at h <;> simp_all
    split at h <;> simp_all
    obtain ⟨rfl,rfl⟩ := h
    simp_all [Packed674.Wire.readRow,guard]
  · exact h

theorem payload_eq (l : Layer) (row : ByteArray) :
    row.extract 0 (if l == .first then 224 else 256) = l.payload row := by cases l <;> rfl
'''
    src+=part(301,'theorem openRows_valid {l : Layer}','end Packed674.Wire')
    src+=part(339,'variable {L : Log} {c t : Cursor} {l : Layer} {cs : Array (FE2 × FE2)} {poly : Array FE2}\n    {root : Digest} {size : Nat} {out : Array Sample}\n\ntheorem readRow_state','theorem auth_run (h : Success L (authenticate').replace('theorem readRow_state','theorem trial_readRow_state')
    src=src.replace('Layer.ascend_valid','ascend_valid').replace('Layer.insert_valid','insert_valid').replace('l.Valid root','Valid l root').replace('openRows','trialOpenRows').replace('          exact ⟨vl,.step hx','          rw [payload_eq] at hd\n          have hrow := read_trial_row hrow\n          exact ⟨vl,.step hx').replace(':= readRow_state hrow',':= readRow_state (read_trial_row hrow)')
    src+='''
end Packed674.Columns14.Trial
#print axioms Packed674.Columns14.Trial.trialOpenRows_valid
'''
    src=re.sub(r"(?<![.\w])insert\b","Layer.insert",src)
    (out/'JointEvidence.lean').write_text(src)

    # Invert a successful opening including the tagged final draw.
    src='''import JointEvidence
namespace Packed674.Columns14.Trial
open RecursionFast Lvm Packed674.Wire Machine
open Reader (PartialOpening state start advanceClaim equation rawTail tailPoly)
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
set_option linter.constructorNameAsVariable false
variable {L : Log} {c t i j : Cursor} {s z : PartialOpening} {l : Layer}
  {root : Digest} {cs : Array (FE2 × FE2)} {p : Array FE2} {n : Nat} {rows : Array Sample}

'''
    src+=part(318,'theorem expand_chain {L : Log}','end Packed674.Wire').replace('l.expand ','morePositions l ').replace('Layer.expand','morePositions').replace('l.draw a','trialDraw l a').replace('Layer.draw','trialDraw')
    src+=part(335,'theorem take_ok {b : ByteArray}','theorem advance_ok').replace('take_ok','take_raw').replace('(takeBytes n)','(takeBytes n false)').replace('pending := c.pending ++ c.pi.extract c.k (c.k+n)','pending := c.pending').replace('pending := c.pending ++ b','pending := c.pending')
    src+='''
structure AuthAt (L : Log) (l : Layer) (root : Digest) (cs : Array (FE2 × FE2))
    (p : Array FE2) (r : BEEP.Request) (rows : Array Sample) (t : Cursor) : Prop where
  anchor : Anchored L r.cursor.st
  mem : (digestBytes r.cursor.st ++ r.cursor.pending,r.state) ∈ L
  finish : Anchored L t.st
  draw : ∃ ps u, (trialDraw l r.state r.nonce).runLog L = some (some (ps,t.st)) ∧
    ps.length = queries l ∧ Evidence l root L cs p ps u #[] rows
  run : ∃ n, Success L (trialRows l root cs p) {r.cursor with st := r.state,pending := .empty} (n,rows) t

theorem auth_at {d : Digest} (a : Anchored L c.st)
    (mem : (digestBytes c.st ++ c.pending,d) ∈ L)
    (h : Success L (trialRows l root cs p) {c with st := d,pending := .empty} (n,rows) t) :
    AuthAt L l root cs p ⟨c,d⟩ rows t := by
  obtain ⟨nonce,u,ps,last,read,draw,len,opened⟩ := rows_trace h
  obtain ⟨_,rfl,_,rfl⟩ := take_raw read
  obtain ⟨st,_,_⟩ := rows_state opened
  refine ⟨a,mem,?_,⟨ps,_,?_,len,(trialOpenRows_valid opened).2⟩,n,h⟩
  · rw [st]
    exact draw_chain ⟨_,a.extend _,mem⟩ draw
  · rw [st]; exact draw

'''
    src+=clip('ColumnInputs','structure EarlyAt (L : Log)','def rawTail')
    src=src.replace('9+draws','9+queries').replace('initialState,w,bytes','initialState,w,d,e,bytes').replace('read,_,seed,auth','read,_,seed,adv,auth').replace('  obtain ⟨d,seen⟩ := auth_at auth (seed_run seed au).1','  obtain ⟨mem,rfl⟩ := advance_ok adv\n  have seen := auth_at (BEEP.TrialProof.seed_run seed au).1 mem auth')
    src+='''
structure LastAt (token : ByteArray) (L : Log) (s : PartialOpening) (i j c t : Cursor) (lambda : FE2)
    (eq : Equation) (b : BEEP.Block) (r : BEEP.Request) (z : Packed674.Wire.State) : Prop where
  fold : ∃ u ss high raw v, BEEP.Folded L 2 (state s) c u b ss z.2.1 ∧
    Success L (takeBytes 1616 false) u raw v ∧ r.cursor = {v with pending := high} ∧
    (taggedQuery (digestBytes u.st ++ high) token).runLog L = some (some r.state) ∧
    highBlock high 1552 = true ∧ z.2.2.2.2.2 = rawTail high ∧
    ∀ a ∈ ss, terminalCheck a (tailPoly high) = true
  seedQuery : b.seed.query = Packed674.Wire.seedQuery i
  samples : s.next.2 = BEEP.seedSamples b.seed.draw j.pending
  auth : ∃ out, AuthAt L .last s.next.1 b.challenges (terminalPad z.2.2.2.2.2 101) r out t
  publicEq : eq = equation s lambda b.challenges z.2.1 (terminalPad z.2.2.2.2.2 101)

theorem last_at {token : ByteArray} {base : Nat} {lambda : FE2} {eq : Equation}
    (seeded : BEEP.Seeded L 2 s.next i j) (anchor : Anchored L c.st)
    (h : LastTrace token L base lambda s c eq t) :
    ∃ b r z, LastAt token L s i j c t lambda eq b r z := by
  obtain ⟨a,ss,y,u,raw,v,r,tag,⟨n,out⟩,fold,_,read,_,_,guarded,checks,logged,auth,_,_,rfl⟩ := h
  obtain ⟨b,hb,rfl,query,samples⟩ := BEEP.folded_run (s := state s) seeded anchor fold
  obtain ⟨au,_⟩ := folds_run hb.run anchor
  have eq := (take_raw read).2.2.2
  subst v
  let high := restoredHigh raw r
  let cur : Cursor := {u with k := u.k+1616,pending := high}
  have seen := auth_at (c := cur) au (taggedQuery_log logged).1 auth
  exact ⟨b,⟨cur,tag⟩,(s.next,y,#[],s.alphas ++ b.challenges.map Prod.fst,s.terms,rawTail high),
    ⟨u,ss,high,raw,_,hb,read,rfl,logged,guarded,rfl,checks⟩,query,samples,⟨out,seen⟩,rfl⟩
'''
    src+=clip('ColumnInputs','structure Run (L : Log)','end Packed674.Columns14.Reader').replace('structure Run (L','structure Run (token : ByteArray) (L').replace('LastAt L','LastAt token L').replace('theorem execution {base','theorem execution {token : ByteArray} {base').replace('OpeningTrace L','OpeningTrace token L').replace('Run L','Run token L')
    for name in ['Seeded','Folded','folded_run']:
        src=src.replace('BEEP.'+name,'BEEP.TrialProof.'+name)
    src=src.replace(':= folds_run',':= BEEP.TrialProof.folds_run')
    src+='''
end Packed674.Columns14.Trial
#print axioms Packed674.Columns14.Trial.execution
'''
    src=src.replace('  claim : z = advanceClaim','  guarded : highBlock e.high 0 = true\n  claim : z = advanceClaim').replace('fold,read,_,seed,adv','fold,read,guarded,seed,adv').replace('samples,seen,group,rfl','samples,seen,group,guarded,rfl')
    (out/'JointExecution.lean').write_text(src)

    # Prove the trial history transcript against the 325-query replay schedule.
    src='''import JointExecution
'''
    src+=clip('ColumnChain','section\nnamespace Packed674.Columns14.Transcript\nopen RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced\nopen Machine Packed674.Wire\nopen Machine.Chain (Span first_match piece piece_empty View initialSpans frontSpans\n  draws four bridge delta Buffered read_one read_many restCount payload on_disk)\nset_option autoImplicit false\nset_option maxHeartbeats 850000\nset_option maxRecDepth 10000\n\nlocal instance : Monad OProg where\n  pure := .ret\n  bind := OProg.bind\n\n-- Specialize','end Packed674.Columns14.Transcript')
    src+='''end Packed674.Columns14.Transcript
end
'''
    src+=clip('ColumnHistory','/-! ## Trace','theorem high_seed')
    src=src.replace('Columns14.Transcript','Columns14.JointChain').replace('Packed674.Wire.seed ','Trial.trialSeed ').replace('folds l samples','Trial.trialFolds l samples').replace('unfold folds at','unfold Trial.trialFolds at').replace('(prices l)','(Trial.trialPrices l)').replace(',price_list,',',BEEP.TrialProof.price_list,')
    src=src.replace('l.expand ','Trial.morePositions l ').replace('Layer.expand','Trial.morePositions').replace('l.draw a','Trial.trialDraw l a').replace('Layer.draw','Trial.trialDraw').replace('l.extra','(if l == .last then 1 else 2)')
    src+='''end Packed674.Columns14.JointChain
end
#print axioms Packed674.Columns14.JointChain.folds_trace
'''
    (out/'JointHistory.lean').write_text(src)

    # Prove the trial replay transcript against the 325-query replay schedule.
    src='''import JointHistory
section
namespace Packed674.Columns14.JointChain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine Packed674.Wire
open Machine.Chain (Span first_match piece piece_empty View initialSpans frontSpans
  draws four bridge delta Buffered read_one read_many restCount payload on_disk)
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
variable {L : Log} {c t : Cursor} {π front v : Proof} {p o : Nat}
def extra (l : Layer) := if l == .last then 1 else 2
section
variable {l : Layer} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {root : Digest} {size : Nat} {out : Array Sample}
'''
    src+=part(339,'theorem rows_offsets {start','theorem auth_bounds').replace('openRows','Trial.trialOpenRows').replace('offsets hrow','offsets (Trial.read_trial_row hrow)').replace('readRow_state hrow','readRow_state (Trial.read_trial_row hrow)')
    src+='''end
'''
    src+=clip('ColumnHistory','theorem high_seed','def extra (l')
    src+=clip('ColumnHistory','theorem counters','  cases l\n')
    src+='''
  obtain ⟨d,mem,run⟩ := auth
  obtain ⟨nonce,u,ps,last,read,draw,len,opened⟩ := Trial.rows_trace run
  obtain ⟨_,rfl,_,rfl⟩ := Trial.take_raw read
  obtain ⟨st,file,_⟩ := Trial.rows_state opened
  obtain ⟨_,pos,pend⟩ := rows_offsets opened (Nat.le_refl _) (by simp [early])
  rw [len] at pos
  simp only [early,Bool.false_eq_true,↓reduceIte] at pend
  exact ⟨file,pos,pend,d,ps,mem,by rw [st]; exact draw⟩

'''
    src+=clip('ColumnHistory','theorem auth_route','end Packed674.Columns14.Transcript')
    src+='''end Packed674.Columns14.Transcript
end
'''
    src+=clip('ColumnHistory','/-! ## History','end Packed674.Columns14.Transcript')
    src=src.replace('Columns14.Transcript','Columns14.JointChain').replace('Reader.draws','Trial.queries').replace('Reader.draw ','Trial.trialDraw ').replace('draw_route14','draw_route').replace('Packed674.Wire.seed ','Trial.trialSeed ').replace('Reader.EarlyAt','Trial.EarlyAt').replace('Reader.Run L','Trial.Run token L').replace('theorem starting {','theorem starting {token : ByteArray} {').replace('theorem history {','theorem history {token : ByteArray} {')
    src=src.replace('Success L (Reader.authenticate14 l root cs poly) c','∃ d, (digestBytes c.st ++ c.pending,d) ∈ L ∧ Success L (Trial.trialRows l root cs poly) {c with st := d,pending := .empty}').replace('fp kp bp auth run.group','fp kp bp ⟨_,run.auth.mem,auth⟩ run.group')
    src=src.replace('(folds_run ','(BEEP.TrialProof.folds_run ').replace('(seed_run ','(BEEP.TrialProof.seed_run ').replace('11120','10864').replace('12168','11912').replace('⟨_,_,_,fold,_⟩ := last.fold','⟨_,_,_,_,_,fold,_⟩ := last.fold').replace('Extractor.virtual14','JointPrefix.virtual14').replace('Input.Captured','Input.TrialCaptured')
    src+='''end Packed674.Columns14.JointChain
end
#print axioms Packed674.Columns14.JointChain.history
'''
    (out/'JointReplay.lean').write_text(src)

    # Prove the trial accepted transcript against the 325-query replay schedule.
    src='''import JointReplay
'''
    src+=clip('ColumnHistory','namespace Packed674.Columns14\nopen RecursionFast','attribute [local irreducible] Compact.eval').replace('namespace Packed674.Columns14\n','namespace Packed674.Columns14.TrialEntry\n').replace('shortFrontBytes + 16 ≤ pi.size ∧ Input.HighGuards pi ∧','19638 ≤ pi.size ∧').replace('Input.restore','Trial.unpack').replace('Front.expand pi','Front.expand logical').replace('Packed674.Wire.seed ','Trial.trialSeed ').replace('Transcript.','JointChain.').replace('Extractor.virtual14','JointPrefix.virtual14').replace('Reader.Run L','Trial.Run (pi.extract PolyLog.tokenAt (PolyLog.tokenAt+32)) L').replace('    Reader.Bytes pi initial e ∧\n','').replace('Input.Captured','Input.TrialCaptured')
    src+='''
attribute [local irreducible] Compact.eval liveOk Front.expand Trial.unpack Trial.trialOpening14 Compact.capture Front.schedule P17B Lvm6.V.driveN Trial.trialSeed Trial.OpeningTrace project14 fastCheck
theorem executed {L : Log} {vk c : Digest} {pi : Proof}
    (valid : layout pi = true) (accepted : (Trial.verify vk c pi).runLog L = some true)
    (clean : ¬FullBad L) : Executed L vk c pi := by
  obtain ⟨_,logical,restore,run⟩ := Trial.unpacked accepted
  obtain ⟨room,front,a,st,u,initial,expand,size,hdr,q₀,q₁,anchor,seeded,rest⟩ := Trial.start_ok run
  obtain ⟨last,r,eq,t,anchored,walk,off,empty,live,capture,opened,check⟩ := Trial.after_seed _ _ rest
  obtain ⟨len,same,_⟩ := layout_spec valid restore expand
  have trace := Trial.opening_trace opened
  have al := anchored (BEEP.TrialProof.seed_run seeded anchor).1
'''
    src+=clip('ColumnHistory','  let i : Packed674.Wire.Cursor := {pi := logical','end Packed674.Columns14\n').replace('BEEP.Seeded','BEEP.TrialProof.Seeded').replace('Packed674.Wire.seed_run','BEEP.TrialProof.seed_run').replace('Reader.execution','Trial.execution').replace('  have layout := run.layout restore first rfl rfl al pu ku\n  have room := (Input.restore_spec restore).2.1.2','  have room : 17888 ≤ logical.size := le_trans (by decide) room').replace('Transcript.','JointChain.').replace('len,guards,','len,').replace('run,layout,mix','run,mix').replace('sameTarget,check⟩','sameTarget,fastCheck_spec check⟩')
    src+='''end Packed674.Columns14.TrialEntry
#print axioms Packed674.Columns14.TrialEntry.executed
'''
    (out/'JointAccepted.lean').write_text(src)

    # Identify the frozen prefixes and seed inputs of each trial layer.
    src='''import JointAccepted
namespace Packed674.BEEP.TrialProof
open RecursionFast Lvm Packed674.Wire Packed674.Columns14
variable {L : Log} {c t : Cursor}
'''
    src+=(part(335,'theorem seed_logged','def seedRoot')+part(335,'theorem seed_root','theorem seed_cutoff')).replace('(seed l)','(Trial.trialSeed l)').replace('unfold seed at','unfold Trial.trialSeed at').replace('(seedPrice l)','(Trial.seedPrice l)')
    src+='''end Packed674.BEEP.TrialProof
'''
    s=clip('ColumnTrail','/-! ## Trail','def layerBase')+'end\nend Packed674.Columns14.Transcript\nend\n'
    s+='section\nnamespace Packed674.Columns14.Transcript'+(d/'ColumnTrail.lean').read_text().rsplit('namespace Packed674.Columns14.Transcript',1)[1]
    s=s.replace('Columns14.Transcript','Columns14.JointChain').replace('Transcript.','JointChain.').replace('Policy.','JointDomain.').replace('12040','11784').replace('12136','11880').replace('13088','12832')
    s=re.sub(r'\b(Seeded|Folded|seed_capture)\b',r'BEEP.TrialProof.\1',s).replace('Packed674.Wire.seed_logged','BEEP.TrialProof.seed_logged').replace('Packed674.Wire.seed_root','BEEP.TrialProof.seed_root')
    s=re.sub(r'\b(seedData|rowsBefore)\b',r'JointDomain.Seed.\1',s).replace('Position k','JointDomain.Position k').replace('Seed.select','JointDomain.Seed.select')
    src+=s+'''\n#print axioms Packed674.Columns14.JointChain.Trail.messageAt
'''
    (out/'JointTrail.lean').write_text(src)

    # Determine the first weight from the trial history.
    src='''import JointTrail
'''
    src+=clip('ColumnLater','/-! ## FrontData','/-! ## RowRead').replace('Columns14.Transcript','Columns14.JointChain').replace('Packed674.Wire.seed ','Trial.trialSeed ').replace('theorem first_weight (','theorem first_weight {token : ByteArray} (').replace('Reader.Run L','Trial.Run token L')
    src+='''#print axioms Packed674.Columns14.JointChain.first_weight
'''
    (out/'JointFrontData.lean').write_text(src)

    # Compute all pre-response seed, mix, grid, fold and draw events from histories.
    src='''import JointFrontData
import ColumnCoverage
namespace Packed674.Columns14.JointDomain.Replay
'''
    src+=clip('ColumnCoverage','open RecursionFast','private theorem test_skip_excess').replace('samplesAt seedFeed','samplesAt')
    src+='''
open Machine.Chain (absorbed)
open Transcript (firstWeightAt FrontData firstLoss firstPrice highAt fourAt rootAt)
attribute [local irreducible] JointDomain.keys JointDomain.coordinates JointDomain.maskLimit
def dataAt (pre t : Log) (k : Fin 3) := JointDomain.Seed.seedData k pre (rootAt t k)
variable {k : Fin 3}
'''
    src+=part(356,'def morePos (l : Layer)','def drawPos (l : Layer)').replace('l.draws','Trial.queries l').replace('l.positions','Trial.positions l')
    src+=clip('ColumnLater','def drawPos (l : Layer)','theorem readDraw').replace('l.positions','Trial.positions l').replace('extra l','Trial.extra l')
    src+=clip('ColumnLater','def positionsAt (t : Log)','\n').replace('extra l','Trial.extra l')+'\n'
    src+=part(356,'def rowInputs (x : Position k','theorem early_row')
    src+=clip('ColumnLater','def rowsAt (k : Fin 3)','theorem Trail.rowsAt')
    src+=clip('ColumnLater','def mixInput (u : Assignment keys)','def exactInput')
    src+=clip('ColumnLater','def step (a : MixInput)','variable {L t : Log}')
    src+=clip('ColumnTrail','def messageAt (k : Fin 3)','attribute [local irreducible] Seed.select')
    src+='''
abbrev Base (x : Position k → Word) := Log → ByteArray → Log → Seed.LayerState x 4
def seedFeed (x : Position k → Word) (p : Nat) (f : Base x) : Seed.Feed x 4 :=
  fun pre q t => (f pre q t,(samplesAt t p).toList)
'''
    src+=clip('ColumnTrail','def layerBase {u : Assignment keys}','theorem post_layer').replace('chartAt u','Seed.chartAt u')
    grid=clip('ColumnCoverage','private theorem test_skip_excess','def firstLoss')
    grid=grid.replace('Test.skip.excess = 0 := rfl','OrdinaryTest Test.skip := skip_ok').replace('(BEEP.Grid.sampleTest (α := α) (P := P) (pre := pre) (post := post) S h n).excess = 0 := rfl','OrdinaryTest (BEEP.Grid.sampleTest (α := α) (P := P) (pre := pre) (post := post) S h n) := ⟨rfl,fun a => JointDomain.follow_away _ a⟩').replace("(BEEP.Grid.choose x s h' n).excess = 0","OrdinaryTest (BEEP.Grid.choose x s h' n)").replace("(test h' n).excess = 0","OrdinaryTest (test h' n)").replace('(BEEP.Grid.parse test gs h k xs q).excess = 0','OrdinaryTest (BEEP.Grid.parse test gs h k xs q)').replace('excess_zero','ordinary').replace('_excess','_ok')
    src+=grid
    src+=clip('ColumnCoverage','def firstMix (u : Assignment keys)','end\nend Packed674.Columns14.Transcript').replace('grid_parse_excess_zero','grid_parse_ordinary').replace('grid_choose_excess_zero','grid_choose_ordinary').replace('Reader.draws (tree k)','Trial.queries (tree k)').replace('Binding.extra k pre root','JointBinding.exceptions (tree k) pre').replace('(sites k','(trial_sites k').replace(',rfl⟩',',⟨rfl,fun a => JointDomain.follow_away _ a⟩⟩').replace('⟨Test.skip,⟨rfl,fun a => JointDomain.follow_away _ a⟩⟩','⟨Test.skip,skip_ok⟩').replace('by unfold priceSwitch; split <;> rfl','by unfold priceSwitch; split; exact ⟨rfl,fun a => JointDomain.follow_away _ a⟩; exact skip_ok')
    src=src.replace('Position k','JointDomain.Position k').replace('Position l','JointDomain.Position l').replace('domainSize k','JointDomain.domainSize k').replace('Assignment keys','Assignment JointDomain.keys').replace('maskLimit u','JointDomain.maskLimit u').replace('coordinates u','JointDomain.coordinates u').replace('Policy.','JointDomain.').replace('Seed.','JointDomain.Seed.').replace('JointDomain.JointDomain.','JointDomain.')
    src=src.replace('ps.take Trial.queries l','ps.take (Trial.queries l)').replace('open Transcript (firstWeightAt ','open Transcript (').replace('firstWeightAt','JointChain.firstWeightAt')
    src=src.replace('def laterMix (u', '''theorem switch_ok (price : Nat) (bad : Finset (Fin 1 → E2)) :
    OrdinaryTest (priceSwitch price bad) := by
  unfold priceSwitch
  split
  · exact ⟨rfl,fun a => JointDomain.follow_away _ a⟩
  · exact skip_ok

def laterMix (u''').replace('by unfold priceSwitch; split; exact ⟨rfl,fun a => JointDomain.follow_away _ a⟩; exact skip_ok','switch_ok _ _')
    src=src.replace('def laterMix (u','''def ordinarySwitch (price : Nat) (bad : Finset (Fin 1 → E2)) :
    {t : Test // t.excess = 0 ∧ ∀ a, JointDomain.Away (t.run a)} :=
  ⟨priceSwitch price bad,switch_ok price bad⟩

def laterMix (u''').replace('⟨priceSwitch (9+Trial.queries (tree k)) bad,switch_ok _ _⟩','ordinarySwitch (9+Trial.queries (tree k)) bad')
    src+='''
end
end Packed674.Columns14.JointDomain.Replay
#print axioms Packed674.Columns14.JointDomain.Replay.route
'''
    src=src.replace('open Transcript (FrontData ', 'open JointChain (FrontData)\nopen Transcript (')
    (out/'JointEvents.lean').write_text(src)

    # Combine the concrete schedule with the adaptive law and draw quota.
    src='''import JointEvents
namespace Packed674.Columns14.JointDomain
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.Balanced Table Finset
open Machine Layer Machine.Future
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
attribute [local irreducible] keys Table.complete coordinates issue

def Selected (e : Events) (L : Log) (u : Assignment keys) : Prop :=
  (∀ i, (Future.book (plans e (Table.complete L u) i) L).failed = false) ∧
  Good (Table.complete L u)

'''
    src+=clip('ColumnQuota','theorem quota {e : Events}','  have miss : (S')
    src=src.replace('Reader.draw (tree k)','Trial.trialDraw (tree k)').replace('Binding.truncHitWeight','JointBinding.truncHitWeight').replace('Seed.threshold k','JointPrice.agree k')
    src+='''
  by_contra! h
  have limit : Trial.allowance (tree k) = JointPrice.agree k + 20 := by fin_cases k <;> decide
  have low : (S.image Fin.val ∪ extra).card ≤
      Trial.allowance (tree k) + JointBinding.truncHitWeight (tree k).idx pre := by
    have := card_union_le (S.image Fin.val) extra
    have : (S.image Fin.val).card ≤ S.card := card_image_le
    omega
  rw [eq] at clean draw live
  have safeDraw := Future.safe ne live
  change p.issue pre _ = (Trial.pricedDraw (tree k) pre (S.image Fin.val ∪ extra)).run at issued
  rw [issued,Trial.pricedDraw_live low clean rfl draw,Future.hit] at safeDraw
  exact of_decide_eq_false safeDraw covered

theorem concrete_law : MaskLaw (FiatShamir.combined (price Replay.route.events)) :=
  unifiedLaw Replay.route.events
end
end Packed674.Columns14.JointDomain
#print axioms Packed674.Columns14.JointDomain.quota
#print axioms Packed674.Columns14.JointDomain.concrete_law
'''
    (out/'JointQuota.lean').write_text(src)

    # Assign the seed and four fold tests to the recovered history.
    src='''import JointQuota
'''
    s=clip('ColumnQuota','/-! ## Scheduled','/-! ## Quota').replace('Columns14.Policy','Columns14.JointDomain').replace('Domain.Good','Good').replace('Packet.HiddenOK','HiddenOK').replace('Input.Matches','Input.TrialMatches').replace('(sites k','(trial_sites k').replace('(completed_points L u k)','(fun j z h => (logged_coordinate (tree k) k (by fin_cases k <;> decide) L u j z h).symm)')
    s=re.sub(r'\b(rowsBefore|mask_slot|chartAt|chartAt_slot)\b',r'Seed.\1',s)
    s=s.replace('structure Posted', '''theorem Good.repeats {u : Assignment keys} (good : Good u) (k : Fin 3) :
    ¬ Repeats 16 (coordinates u k) := by
  obtain ⟨a,b,c⟩ := few good
  fin_cases k
  · exact a
  · exact b
  · exact c

structure Posted''').replace('good.2.2.2 k','good.repeats k').replace('sel.2.2.2.2 k','sel.2.repeats k')
    s=s.replace("keys Table.complete coordinates issue","keys Table.complete issue")
    src+=s
    src+='''
section
namespace Packed674.Columns14.JointChain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open PackedTable Table
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece View queryAt queryAt_mem samplesAt drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
variable {L : Log} {v : Proof} {k : Fin 3} {j : Fin L.length}
'''
    s=clip('ColumnTrail','theorem post_layer','end\nend Packed674.Columns14.Transcript').replace('Policy.','JointDomain.').replace('Packed674.Wire.seed_logged','BEEP.TrialProof.seed_logged').replace('Packed674.Wire.seed_root','BEEP.TrialProof.seed_root')
    s=re.sub(r'\b(Seeded|Folded|seed_capture)\b',r'BEEP.TrialProof.\1',s)
    s=re.sub(r'\b(keys|coordinates)\b',r'JointDomain.\1',s)
    s=re.sub(r'\b(seedFeed|layerBase)\b',r'JointDomain.Replay.\1',s)
    s=s.replace('dite_eq_left hr,trail.dataAt','dite_eq_left hr,show JointDomain.Replay.dataAt pre w k = dataAt pre w k from rfl,trail.dataAt')
    src+=s+'''end
end Packed674.Columns14.JointChain
end
#print axioms Packed674.Columns14.JointDomain.Posted.recover
#print axioms Packed674.Columns14.JointChain.post_layer
'''
    (out/'JointPost.lean').write_text(src)

    # Reconstruct the weights at the two later layers.
    src='''import JointPost
'''
    s=clip('ColumnLater','/-! ## RowRead','open Machine.Chain (morePos')
    s+='''open Machine.Chain (row_slices early_row absorbed absorbed_group challengesAt)
open JointDomain.Replay (morePos drawPos rowInputs)
variable {L t : Log} {p n m : Nat} {s : Digest} {v : Proof} {l : Layer} {a d : Digest}
    {nonce : ByteArray} {ps out : List Nat}
'''
    s+=part(356,'theorem expand_pos (h : (l.expand','def positionsAt').replace('l.expand ','Trial.morePositions l ').replace('Layer.expand','Trial.morePositions').replace('l.draw a','Trial.trialDraw l a').replace('Layer.draw','Trial.trialDraw').replace('l.extra','Trial.extra l')
    s+=clip('ColumnLater','theorem Trail.positionsAt','theorem firstRows_eq').replace('Reader.draw ','Trial.trialDraw ').replace('readDraw','draw_pos').replace('Transcript.positionsAt','JointDomain.Replay.positionsAt').replace('extra l','Trial.extra l')
    s+='''section
variable {k : Fin 3} {root : Digest} {cs : Array (FE2 × FE2)}
    {poly : Array FE2} {c : Cursor} {rows out : Array Packed674.Sample}
'''
    s+=part(356,'theorem rowInputs_eq (x : Position','end\nend Packed674.Machine.Chain').replace('ev : Evidence','ev : Trial.Evidence')
    s+='''end
'''
    s+=clip('ColumnLater','theorem Trail.rowsAt','  fin_cases k').replace('Reader.AuthAt','Trial.AuthAt').replace('Reader.draws','Trial.queries').replace('Transcript.rowsAt','JointDomain.Replay.rowsAt').replace('counters early authAt.anchor auth','counters early authAt.anchor ⟨_,authAt.mem,auth⟩').replace('extra (tree k)','Trial.extra (tree k)')
    s+='''
  obtain ⟨nonce,u,ps,last,read,draw,len,opened⟩ := Trial.rows_trace auth
  obtain ⟨_,rfl,_,rfl⟩ := Trial.take_raw read
  obtain ⟨st,_,_⟩ := Trial.rows_state opened
  have ev := (Trial.trialOpenRows_valid opened).2
  have read := rowInputs_eq x early consistent ev
  rw [len] at read
  rw [st] at endAt
  rw [h.positionsAt clean afterDraw endAt draw]
  exact read
end
end Packed674.Columns14.Transcript
end
'''
    s+=clip('ColumnLater','/-! ## Later','def fourAt')
    s+='''open JointDomain.Replay (mixInput step nextWeightAt rowsAt)
open Transcript (fourAt highAt)
'''
    s+=clip('ColumnLater','variable {L t : Log} {k : Fin 3} {b : BEEP.Block}','def mixInput').replace('fold : Folded','fold : BEEP.TrialProof.Folded')
    s+=clip('ColumnLater','def exactInput','def step')
    s+=(d/'ColumnLater.lean').read_text().split('def lastWeightAt')[1].split('\n',1)[1]
    s=s.replace('Columns14.Transcript','Columns14.JointChain').replace('Policy.','JointDomain.').replace('Reader.EarlyAt','Trial.EarlyAt')
    s=re.sub(r'\b(Position|domainSize|keys|coordinates)\b',r'JointDomain.\1',s)
    s=s.replace(' Finish L',' BEEP.Finish L').replace('[Finish,','[BEEP.Finish,').replace('rw [Transcript.fourAt,eq','rw [Transcript.fourAt,show Policy.blockAt k = JointDomain.blockAt k from rfl,show Policy.seedAt k = JointDomain.seedAt k from rfl,eq').replace('  rw [mixInput,f,high','  have high : Transcript.highAt t l = e.high := by unfold JointChain.highAt at high; unfold Transcript.highAt; rw [show Policy.seedAt l = JointDomain.seedAt l from rfl]; exact high\n  rw [mixInput,f,high')
    s=re.sub(r'(?<![.\w])(mixInput|nextWeightAt|step)\b',r'JointDomain.Replay.\1',s).replace('open JointDomain.Replay (JointDomain.Replay.mixInput JointDomain.Replay.step JointDomain.Replay.nextWeightAt rowsAt)','open JointDomain.Replay (rowsAt)').replace('@JointDomain.Replay.step','@step')
    src+=s+'''\n#print axioms Packed674.Columns14.JointChain.Trail.next_weight
'''
    (out/'JointLater.lean').write_text(src)

    # Check trial switch against the concrete event schedule.
    src='''import JointLater
'''
    s=clip('ColumnStart','/-! ## SwitchPost','/-! ## Grid')
    s=s.replace('theorem switch_price',part(348,'theorem evidence_count','theorem round_count').replace('ev : Evidence','ev : Trial.Evidence')+'theorem switch_price')
    s=s[:s.index('  have evidence :')]+'  have evidence := ev\n'+s[s.index('  refine switch_count'):]
    s=s.replace('Columns14.Transcript','Columns14.JointChain').replace('Policy.','JointDomain.').replace('Transcript.earlyPolyAt','JointDomain.Replay.earlyPolyAt').replace('Reader.AuthAt','Trial.AuthAt').replace('Reader.EarlyAt','Trial.EarlyAt').replace('Reader.draws','Trial.queries').replace('Packed674.Wire.seed_run','BEEP.TrialProof.seed_run').replace(' (width : LeafReader)','').replace('switch_price run width','switch_price run').replace('counters early run.auth.anchor auth','counters early run.auth.anchor ⟨_,run.auth.mem,auth⟩')
    s=s.replace('  rw [JointDomain.Replay.earlyPolyAt,msg,high]', '''  change JointDomain.Replay.messageAt k x pre t = _ at msg
  have high : Transcript.highAt t l = e.high := by
    unfold JointChain.highAt at high
    unfold Transcript.highAt
    rw [show Policy.seedAt l = JointDomain.seedAt l from rfl]
    exact high
  rw [JointDomain.Replay.earlyPolyAt,msg,high]''').replace('messageAt k x','messageAt l x')
    s=re.sub(r'(?<![.\w])(keys|coordinates|primary|Selected|Position)\b',r'JointDomain.\1',s)
    s=re.sub(r'(?<![.\w])(route|laterMix|mixInput|earlyPolyAt)\b',r'JointDomain.Replay.\1',s)
    s=s.replace('Seed.select','JointDomain.Seed.select').replace('rowsBefore','JointDomain.Seed.rowsBefore')
    s=s.replace('Reader.Run L','Trial.Run token L').replace('theorem endpoint_data (','theorem endpoint_data {token : ByteArray} (').replace('theorem endpoint {cl','theorem endpoint {token : ByteArray} {cl')
    src+=s+'''#print axioms Packed674.Columns14.JointChain.switch_clear14
#print axioms Packed674.Columns14.JointChain.endpoint
'''
    (out/'JointSwitch.lean').write_text(src)

    # Check trial grid against the concrete event schedule.
    src='''import JointSwitch
'''
    s='/-! ## Grid'+(d/'ColumnStart.lean').read_text().split('/-! ## Grid')[1]
    s=s.replace('Columns14.Transcript','Columns14.JointChain').replace('Policy.','JointDomain.').replace('Reader.Run L','Trial.Run token L').replace('structure Start (L','variable {token : ByteArray}\nstructure Start (token : ByteArray) (L').replace('Start L v','Start token L v')
    s=re.sub(r'(?<![.\w])(keys|coordinates|primary|Selected|Position|maskLimit)\b',r'JointDomain.\1',s)
    s=re.sub(r'(?<![.\w])(route|grid|messageAt|dataAt)\b',r'JointDomain.Replay.\1',s)
    s=re.sub(r'(?<![.\w])(seed_run|seed_capture|Seeded)\b',r'BEEP.TrialProof.\1',s)
    s=s.replace('Seed.select','JointDomain.Seed.select').replace('rowsBefore','JointDomain.Seed.rowsBefore')
    s=s.replace('  have same := data_read (pre := pre) (more := (q,default)::more.reverse) tr.len','''  have same : JointDomain.Replay.dataAt pre (((q,default)::more.reverse) ++ t) 0 =
      JointDomain.Replay.dataAt pre t 0 := by
    unfold JointDomain.Replay.dataAt Transcript.rootAt queryAt
    rw [lookup tr.len _ (by decide)]''').replace('  rw [same,data]','''  rw [same]
  exact congrArg (fun y => JointDomain.Seed.select (JointDomain.coordinates u 0) y initial.2.toList) data''')
    src+=s+'''\n#print axioms Packed674.Columns14.JointChain.Start.good
'''
    (out/'JointGrid.lean').write_text(src)

    # Check trial roots against the concrete event schedule.
    src='''import JointGrid
namespace Packed674.JointBinding
open RecursionFast
variable {l : Layer} {root : Digest} {L : Log}
'''
    src+=part(341,'theorem Linked.preimage','theorem Checked.preimage').replace('l.Linked','Linked l').replace('· exact ⟨a,b,he⟩','· refine ⟨a,b,?_⟩; cases l <;> exact he')
    src+='''end Packed674.JointBinding
namespace Packed674.Columns14.JointChain
open RecursionFast Lvm Lvm.FS Packed674.Wire Machine
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

variable {L : Log} {c t : Cursor}
'''
    s=part(335,'theorem seed_cutoff','end Packed674.Wire')+part(338,'structure FrozenRoot','end Packed674.Machine')
    src+=s.replace("seed_logged h","BEEP.TrialProof.seed_logged h").replace("seed_root h","BEEP.TrialProof.seed_root h").replace('seedPrice l','Trial.seedPrice l').replace('(seed l)','(Trial.trialSeed l)').replace('FrozenRoot','TrialFrozenRoot').replace('seed_cutoff','trial_cutoff')
    src+='''end Packed674.Columns14.JointChain
'''
    s=clip('ColumnPosted','/-! ## Roots','/-! ## Hidden')
    s=s[:s.index('  have evidence :')]+'  have evidence := ev\n'+s[s.index('  cases evidence with'):]
    s=s.replace('Columns14.Transcript','Columns14.JointChain').replace('Reader.AuthAt','Trial.AuthAt').replace('Reader.EarlyAt','Trial.EarlyAt').replace('FrozenRoot','TrialFrozenRoot').replace(' (width : LeafReader)','').replace(" width","").replace('l.leaf_range','l.trial_leaf_range').replace('1 < l.count','1 < Trial.sites l')
    s=s.replace('variable {L','variable {token : ByteArray} {L').replace('Start L v','Start token L v')
    s=re.sub(r'(?<![.\w])(keys|coordinates|primary|Selected|Position|maskLimit)\b',r'JointDomain.\1',s)
    s=re.sub(r'(?<![.\w])(route|firstMix|messageAt)\b',r'JointDomain.Replay.\1',s)
    s=re.sub(r'(?<![.\w])(firstLoss|firstPrice)\b',r'Transcript.\1',s)
    s=s.replace('Seed.select','JointDomain.Seed.select').replace('rowsBefore','JointDomain.Seed.rowsBefore')
    src+=s+'''#print axioms Packed674.Columns14.JointChain.Start.roots
#print axioms Packed674.Columns14.JointChain.Start.finish
'''
    (out/'JointRoots.lean').write_text(src)

    # Assign all three layer histories to the concrete event schedule.
    src='''import JointRoots
namespace Packed674.Columns14.JointChain
open RecursionFast Lvm Lvm6 Lvm6.Balanced Table Machine LeanVM.Parameters
theorem completed_points (L : Log) (u : Assignment JointDomain.keys) (k : Fin 3) :
    PointsOK (Table.complete L u) L k := by
  intro j z log
  exact (JointDomain.logged_coordinate (tree k) k (by fin_cases k <;> decide) L u j z log).symm
end Packed674.Columns14.JointChain
'''
    s='/-! ## WeightRead'+(d/'ColumnPosted.lean').read_text().split('/-! ## WeightRead')[1]
    s=s.replace('Columns14.Transcript','Columns14.JointChain').replace('Policy.','JointDomain.').replace('variable {L','variable {token : ByteArray} {L').replace('Start L v','Start token L v').replace('11120','10864').replace('⟨_,_,_,f₂,_⟩','⟨_,_,_,_,_,f₂,_⟩')
    s=re.sub(r'(?<![.\w])(keys|coordinates)\b',r'JointDomain.\1',s)
    s=re.sub(r'(?<![.\w])(route|middleWeightAt|lastWeightAt|mixInput)\b',r'JointDomain.Replay.\1',s)
    src+=s+'''\n#print axioms Packed674.Columns14.JointChain.Start.posts
'''
    (out/'JointPosted.lean').write_text(src)

    # Connect the three roots, both early blocks and the logged tail to the extractor.
    src='''import JointPosted
namespace Packed674.Columns14.JointInput
open RecursionFast Lvm Packed674.Wire Machine
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
variable {pi logical : Proof} {k : Fin 3}

def Slices (pi logical : Proof) := 19638 ≤ pi.size ∧ TrialEntry.sameSlices pi logical = true

theorem Slices.eq (h : Slices pi logical) (k : Fin 3) :
    pi.extract (rootOffset k) (rootOffset k+32) = logical.extract (rootOffset k) (rootOffset k+32) ∧
    (k = 2 ∨ pi.extract (highOffset k) (highOffset k+64) = logical.extract (highOffset k) (highOffset k+64)) := by
  have ok := h.2
  simp only [TrialEntry.sameSlices,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  exact ok k (List.mem_finRange k)
'''
    src+=clip('ColumnInputs','theorem high_bytes (l','theorem HighBytes.read')
    src+='''
theorem restored_high (h : Slices pi logical) (k : Fin 3) (early : k ≠ 2) :
    HighBytes k pi (BEEP.highFour (logical.extract (highOffset k) (highOffset k+64))) := by
  rw [← (h.eq k).2.resolve_left early]
  exact high_bytes k pi (highOffset k) 4 (le_trans (by fin_cases k <;> decide) h.1) rfl (ite_eq_right early).symm

theorem restored_root (h : Slices pi logical) (u : Cursor)
    (hu : u.pi = logical) (off : u.k = rootOffset k) :
    RootBytes k pi (seedRoot u) := by
  refine ⟨⟨{u with pi := pi},rfl,off,?_,?_⟩⟩
  · change u.k + 32 ≤ pi.size
    rw [off]
    exact le_trans (by fin_cases k <;> decide) h.1
  · simp only [seedRoot,hu,off,(h.eq k).1]
end Packed674.Columns14.JointInput

namespace Packed674.Columns14.Trial
open RecursionFast Lvm Lvm.FS Packed674.Wire Machine Machine.PolyLog
open Reader (PartialOpening rawTail tailPoly)
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
variable {L : Log} {i j c t : Cursor} {s z : PartialOpening} {k next : Fin 3}
  {e : BEEP.Early} {π logical : Proof}
'''
    s=clip('ColumnInputs','theorem EarlyAt.layout','  · obtain ⟨n,auth⟩ := h.auth.run')
    s=s.replace('  · have hi := Input.restored_high restore k\n    rw [show Input.highCount k = 4 from ite_eq_right early] at hi','  · have hi := Input.restored_high restore k early')
    s+='''
  · obtain ⟨n,auth⟩ := h.auth.run
    have ne : (tree k == .last) = false := by fin_cases k <;> first | decide | contradiction
    rw [pt,← fv,← pw]
    exact (JointChain.counters ne h.auth.anchor ⟨_,h.auth.mem,auth⟩).1
  · obtain ⟨n,auth⟩ := h.auth.run
    rw [hv] at kw
    change e.request.cursor.k = u.k + 64 + 136 at kw
    have ne : (tree k == .last) = false := by fin_cases k <;> first | decide | contradiction
    have step := (JointChain.counters ne h.auth.anchor ⟨_,h.auth.mem,auth⟩).2.1
    fin_cases k
    · change e.groupStart.k = e.request.cursor.k + 8 + 15*256 at step
      change t.k = c.k + 4872
      omega
    · change e.groupStart.k = e.request.cursor.k + 8 + 12*256 at step
      change t.k = c.k + 4104
      omega
    · contradiction
'''
    s+=clip('ColumnInputs','structure Bytes (π : Proof)','  obtain ⟨d,ss,high,fold,read,poly,_⟩ := last.fold')
    s=s.replace('Input.restore π = some logical','Input.Slices π logical').replace('Input.','JointInput.').replace('5128','4872').replace('3848','4104').replace('11936','11680').replace('BEEP.Seeded','BEEP.TrialProof.Seeded')
    s=re.sub(r'\b(seed_root|seed_run|folds_run)\b',r'BEEP.TrialProof.\1',s)
    s=s.replace('structure Bytes (π','structure Bytes (L : Log) (π').replace('high₂ : JointInput.HighBytes 2 π e.poly','high₂ : Source 2 π L e.poly').replace('Bytes π initial exec','Bytes L π initial exec').replace('(h : Run L','(clean : ¬FullBad L) (h : Run (π.extract tokenAt (tokenAt+32)) L')
    src+=s+'''
  obtain ⟨d,ss,high,raw,v,fold,read,cur,logged,_,poly,_⟩ := last.fold
  refine ⟨root,by rw [ex]; exact root₁,by rw [ey]; exact root₂,high₀,high₁,?_⟩
  unfold BEEP.Execution.poly
  rw [poly]
  have source := source_tail (le_trans (by decide) restore.1) clean logged
  rw [Source,ite_eq_left rfl] at source ⊢
  obtain ⟨len,nd,j,sz,tok,data⟩ := source
  refine ⟨len,nd,j,sz,tok,fun i hi => (data i hi).trans ?_⟩
  unfold highE tailPoly terminalPad rawTail
  rw [getElem!_pos _ i (by rw [Array.size_ofFn]; omega),Array.getElem_ofFn]
  simp only [hi,ite_true]
end Packed674.Columns14.Trial
#print axioms Packed674.Columns14.Trial.Run.layout
'''
    (out/'JointBytes.lean').write_text(src)

    # Derive degree and stability for a shared completion from the verified guards.
    src='''import JointBytes
namespace Packed674.Columns14.Input
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine RowFold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

def Guarded (l : Fin 3) (p : Array FE2) := ∃ high : Proof,
  highBlock high (if l = 2 then 1552 else 0) = true ∧
  p = Array.ofFn fun i : Fin (highCount l) => readE high (16*i.val)

theorem Guarded.degree {l : Fin 3} {p : Array FE2} (g : Guarded l p) (lo : Nat → E2) :
    4 < (polynomial l lo (highE p)).natDegree ∧
      (polynomial l lo (highE p)).natDegree ≤ Recovery.degree l := by
  refine ⟨?_,Nat.le_of_lt_succ ((degree_bound l _ _).trans_le
    (show supplied l ≤ Recovery.degree l + 1 by fin_cases l <;> decide))⟩
  obtain ⟨high,hb,rfl⟩ := g
  let start := highCount l - 4
'''
    src+=clip('ColumnCandidates','  rw [show (if l = 2 then 1552','  rw [messageInput,ite_eq_right')
    src+='''
  rw [messageInput,ite_eq_right (by omega),Nat.add_sub_cancel_left,highE,
    getElem!_pos _ _ (by rw [Array.size_ofFn]; exact lt),Array.getElem_ofFn]
  rw [show 16*(start+j) = 16*start + 16*j by omega]
  exact fun eq => nz (FE2.toE2_injective (eq.trans FE2.toE2_zero.symm))
end
end Packed674.Columns14.Input
'''
    s=clip('ColumnPosted','/-! ## Hidden','def Roots.visible').replace('Columns14.Transcript','Columns14.JointChain')
    s+='''
structure Guards (e : Execution) : Prop where
  high₀ : Input.Guarded 0 e.first.tail
  high₁ : Input.Guarded 1 e.middle.tail
  high₂ : Input.Guarded 2 e.poly

theorem Start.guards {token : ByteArray} (h : Start token L v π front c w initial last r eq e) :
    Guards e := by
  obtain ⟨_,_,_,_,_,_,first,middle,final⟩ := h.run.stages
  obtain ⟨_,_,high,_,_,_,_,_,_,guarded,poly,_⟩ := final.fold
  exact ⟨⟨_,first.guarded,rfl⟩,⟨_,middle.guarded,rfl⟩,⟨high,guarded,poly⟩⟩

def Roots.visible (h : Roots L initial e) (g : Guards e) :
    ∀ k, JointDomain.Visibility L k := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)))
  · refine ⟨L.take (h.j₀.val+1),initial.1,e.first.block,
      fun u => Input.polynomial 0 (interleaved 1 (pick 1 L h.j₁ e.a.1 u)) (highE e.first.tail),
      rfl,fun _ => g.high₀.degree _,?_⟩
    intro u v eq
    unfold pick
    rw [eq 1 (by decide)]
  · refine ⟨L.take (h.j₁.val+1),e.a.1.1,e.middle.block,
      fun u => Input.polynomial 1 (interleaved 2 (pick 2 L h.j₂ e.b.1 u)) (highE e.middle.tail),
      rfl,fun _ => g.high₁.degree _,?_⟩
    intro u v eq
    unfold pick
    rw [eq 2 (by decide)]
  · exact ⟨L.take (h.j₂.val+1),e.b.1.1,e.last,fun _ => Input.polynomial 2 0 (highE e.poly),
      rfl,fun _ => g.high₂.degree _,fun _ _ _ => rfl⟩
'''
    s+=clip('ColumnPosted','theorem Roots.unhide','/-! ## WeightRead').replace('Reader.Bytes pi initial e','Guards e').replace('Input.AllVisible (h.visible bytes) u','∀ k, (h.visible bytes k).visible u').replace('Packet.HiddenOK','JointDomain.HiddenOK').replace('Columns14.Transcript','Columns14.JointChain')
    s=re.sub(r'(?<![.\w])(keys|coordinates)\b',r'JointDomain.\1',s).replace('Seed.select','JointDomain.Seed.select').replace('rowsBefore','JointDomain.Seed.rowsBefore')
    s=s.replace('theorem Roots.unhide','attribute [local irreducible] JointDomain.keys JointDomain.coordinates Table.complete JointDomain.HiddenOK Input.polynomial\ntheorem Roots.unhide')
    src+=s+'''#print axioms Packed674.Columns14.JointChain.Roots.unhide
'''
    (out/'JointVisible.lean').write_text(src)

    # Freeze authenticated paths and recover the same row on an unambiguous prefix.
    src='''import JointVisible
'''
    def trial_tree(s):
        s=s.replace('Packed674.Binding','Packed674.JointBinding').replace('l.Linked','JointBinding.Linked l').replace('nodeTag','trialTag')
        for a,b in [('count','sites'),('height','depth'),('leaf','leaf'),('deep','deep'),('width','width'),('header','header'),('pair','pair')]:
            s=re.sub(r'\bl\.'+a+r'\b', '(Columns14.Trial.'+b+' l)',s)
            s=re.sub(r'(?<![.\w])(?:Layer\.)?'+a+r'\b','Columns14.Trial.'+b,s)
        names='merkleSize leaf_range sibling_width Opened node_range index_parts index_keys leaf_depth Competing Clear keyMatch firstKey prefixWalk prefixRow NodeRequest LateEdge Unambiguous'.split()
        return re.sub(r'\b('+'|'.join(names)+r')\b',lambda m:'trial_'+m[0],s)
    s='''namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Lvm6.Params17BS
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
'''
    s+=part(338,'def NodeRequest (l','end Packed674.Layer').replace('theorem Linked.freeze','theorem freeze_link').replace('hl.freeze','freeze_link hl')
    s+='end Packed674.Layer\n'
    s+=part(344,'section ScopePackedBinding\n','section ScopePackedVectorRun')
    s+=part(344,'section ScopePackedBindingRow','section ScopePackedFieldEvent')
    src+=trial_tree(s)+'''#print axioms Packed674.Layer.trial_Unambiguous.row
#print axioms Packed674.Layer.trial_Opened.freeze
'''
    (out/'JointFreeze.lean').write_text(src)

    # Relate competing and late requests to the charged set of Merkle nodes.
    src='''import JointFreeze
open private Lvm.Bip.dg_toList_append_mchg from BipartiteMerkle
open private Lvm.Bip.dg_drop_32_append_mchg from BipartiteMerkle
namespace Packed674.JointBinding
open RecursionFast Lvm.Bip Lvm6.Params17BS Layer Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
variable {l : Layer} {i p s cutoff : Nat} {q : ByteArray} {L R : Log} {a root : Digest}
theorem node_width (l : Layer) (i : Nat) : bytes l.idx i.log2 = Columns14.Trial.width l i :=
  (Columns14.Trial.label_eq l i).symm
'''
    s=part(344,'theorem ofU32_bound','\nend\nend Packed674.Binding')
    s+=part(344,'theorem hit_of_earlier','\nend\nend Packed674.Binding')
    s+=part(345,'theorem unique_path','def canonical')
    s+=part(345,'theorem canonical_eq','\nend\nend Packed674.Binding')
    s+=part(346,'theorem pair_length (l','\nend\nend Packed674.Binding')
    s+=part(346,'theorem unique_cut','\nend\nend Packed674.Binding')
    s+='\nend\nend Packed674.Binding\n'
    s+=(d/'PackedRaggedParentHit.lean').read_text().split('import PackedBundle0346')[1]
    s+='\n'+part(348,'namespace Packed674.Binding','end Packed674.Binding')+'end Packed674.Binding\n'
    src+=trial_tree(s).replace('Columns14.Trial.depth l.idx','height l.idx').replace('theorem canonical_eq','attribute [local irreducible] canonical trial_prefixWalk trimMchg\ntheorem canonical_eq').replace('Layer.count','Columns14.Trial.sites').replace('maxHeartbeats 200000','maxHeartbeats 1200000')
    src=src.replace('  rw [canonical,dite_eq_left ex,← clear.walk ex.choose_spec shift eq hi,clear.walk link shift eq hi]', '''  unfold canonical
  split
  next found =>
    exact (trial_Unambiguous.walk clear found.choose_spec shift eq hi).symm.trans
      (trial_Unambiguous.walk clear link shift eq hi)
  next absent => exact (absent ex).elim''')
    src+='''#print axioms Packed674.JointBinding.late_request
'''
    (out/'JointHits.lean').write_text(src)

    # Bind the three draws to frozen Merkle paths and bound late requests.
    src='''import JointHits
'''
    s=part(359,'namespace Packed674.Binding\nopen RecursionFast Lvm Lvm.FS Lvm.Bip Multiproof.TruncatedMerkle Machine Machine.Chain BEEP Layer Finset','theorem paid_draw')
    s+=part(359,'theorem later {d : Digest}','end Packed674.Binding')+'end Packed674.Binding\n'
    s+=part(359,'namespace Packed674.Late\nopen RecursionFast Lvm.FS Finset Machine Machine.Chain','end Packed674.Late')+'end Packed674.Late\n'
    s+=part(359,'namespace Packed674.Binding\nopen RecursionFast Lvm Lvm.FS Lvm.Bip Multiproof.TruncatedMerkle Machine Machine.Chain BEEP Layer Finset','theorem request_ne')
    s+=part(359,'theorem charged (pos : 0 < i)','theorem frozen_draw')
    s+='''def extra (k : Fin 3) (pre : Log) (_ : Digest) := exceptions (tree k) pre
end
end Packed674.Binding
'''
    s=s.replace('Packed674.Binding','Packed674.JointBinding').replace('l.header','Columns14.Trial.header l').replace('Layer.header','Columns14.Trial.header')
    s+=clip('ColumnCoverage','/-! ## DrawHistory','/-! ## Coverage')
    s=s.replace('Columns14.Transcript','Columns14.JointChain').replace('Policy.','JointDomain.').replace('Reader.LastAt L','Trial.LastAt token L').replace('theorem final_draw_history {','theorem final_draw_history {token : ByteArray} {').replace('terminalAt','JointDomain.Replay.terminalAt')
    s=s.replace('⟨u,ss,high,fold,read,poly,_⟩','⟨u,ss,high,raw,vv,fold,read,cur,logged,_,poly,_⟩')
    s=s[:s.index('  obtain ⟨_,_,len,eq⟩ := Packed674.Wire.take_ok read')]+'''  have eq := (Trial.take_raw read).2.2.2
  have len := (Trial.taggedQuery_log logged).2.1
  rw [ByteArray.size_append,show (digestBytes u.st).size = 32 from u.st.size_toArray] at len
  have len : high.size = 1616 := by omega
  have pen : req.cursor.pending = high := by rw [cur]
'''+s[s.index('  obtain ⟨rows,au⟩ := run.auth'):]
    s=s.replace('by rw [eq]; exact endFold.state','by rw [cur,eq]; exact endFold.state')
    s=s.replace('TruncatedMerkle Binding Finset','TruncatedMerkle JointBinding Finset').replace(' Binding.',' JointBinding.').replace('Packed674.Late','Packed674.JointLate').replace('Seeded L','BEEP.TrialProof.Seeded L')
    s=s.replace('(tree k).count','(Trial.sites (tree k))').replace('(tree k).width','Trial.width (tree k)').replace('(tree k).leaf_range','(tree k).trial_leaf_range')
    s=re.sub(r'\b(NodeRequest|Opened|Unambiguous)\b',r'trial_\1',s)
    s=s.replace('Reader.draw ','Trial.trialDraw ').replace('Reader.draws','Trial.queries').replace('Position k','JointDomain.Position k').replace('Assignment keys','Assignment JointDomain.keys')
    s=s[:s.index('  fin_cases k\n  · change (Trial.trialDraw')]+'''  unfold Trial.trialDraw at draw
  split at draw
  · obtain ⟨d,mem,h⟩ := Layer.query_inv draw
    dsimp only at h
    split at h
    next pay => exact ⟨d,mem,pay⟩
    next => cases h
  · cases draw

'''+s[s.index('structure Bound (L'):]
    s=s.replace('theorem charged (pos','open Packed674.Columns14\ntheorem charged (pos').replace('theorem admit_late','attribute [local irreducible] JointBinding.canonical JointBinding.charge JointLate.pool JointLate.Bad\ntheorem admit_late')
    src+=s+'''#print axioms Packed674.Columns14.JointChain.bind_tree
'''
    (out/'JointBind.lean').write_text(src)

    # Cover sampled positions by matches or charged exceptions.
    src='''import JointBind
namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery Columns14
open scoped Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1300000
section
variable {l : Layer} {root : Digest} {L : Log} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {ps : List Nat} {u : Wire.Cursor} {rows out : Array Sample}
'''
    s=part(344,'theorem evidence_in (ev : Wire.Evidence','theorem read_last')+'end\n'
    s+=part(344,'theorem sampled {k : Fin 3}','end\nend Packed674.Machine')
    s+='variable {k : Fin 3} {L : Log}\n'+part(352,'theorem positions_bound {root','theorem pure_candidate')
    s+='end\nend Packed674.Machine\n'
    s+=clip('ColumnCoverage','/-! ## Coverage','/-- The scored Merkle')
    s+=(d/'ColumnCoverage.lean').read_text().split('simp_all [Packed674.Wire.readRow,guard]')[-1]
    s=s[:s.index('  have evidence :')]+'''  have evidence := ev
'''+s[s.index('  let x := coordinates'):]
    s=s.replace('Columns14.Transcript','Columns14.JointChain').replace('Policy.','JointDomain.').replace('Packed674.Late','Packed674.JointLate').replace('Binding.extra','JointBinding.extra').replace('open Binding Multiproof','open JointBinding JointLedger Multiproof').replace('Reader.AuthAt','Trial.AuthAt').replace(' (width : LeafReader)','').replace('auth width early','auth early')
    s=re.sub(r'(?<![.\w])(keys|coordinates|primary|Selected|Position|domainSize|maskLimit)\b',r'JointDomain.\1',s)
    s=re.sub(r'(?<![.\w])(route|drawSites|polynomials)\b',r'JointDomain.Replay.\1',s)
    s=re.sub(r'\b(evidence_in|evidence_at|sampled|positions_bound|Opened|sites)\b',r'trial_\1',s)
    s=s.replace('Wire.Evidence','Columns14.Trial.Evidence').replace('Seeded L','BEEP.TrialProof.Seeded L').replace('Seed.','JointDomain.Seed.').replace('rowsBefore','JointDomain.Seed.rowsBefore').replace('Input.RootBytes','JointInput.RootBytes').replace('Input.HighBytes k π high','PolyLog.Source k π L high').replace('Packet.HiddenOK','JointDomain.HiddenOK').replace('Input.LayerFacts','Input.TrialLayerFacts')
    s=s.replace('  rw [hf,hr,hc,hp]','''  have er : Transcript.rootAt (drawPast k t) k = rootAt (drawPast k t) k := rfl
  rw [er,hf,hr,hc,hp]''')
    s=s.replace('bindingCost','JointLedger.bindingCost').replace('  rw [preEq]','  rw [preEq]; rfl')
    src+=s+'''\n#print axioms Packed674.Columns14.JointChain.DrawHistory.recover
'''
    (out/'JointCoverage.lean').write_text(src)

    # Recover all layers and close the recursive submission certificate.
    src='''import JointCoverage
'''
    s=clip('ColumnCertificate','/-! ## LastRecovery','/-! ## Certificate')
    s=s.replace('Columns14.Transcript','Columns14.JointChain').replace('Policy.','JointDomain.').replace('Packed674.Late','Packed674.JointLate').replace('Binding.retro','JointBinding.retro').replace('bindingCost','JointLedger.bindingCost').replace('Reader.EarlyAt','Trial.EarlyAt').replace('(width : LeafReader) ','').replace(' width ',' ').replace('Seeded L','BEEP.TrialProof.Seeded L')
    s=s.replace('⟨_,ss,high,fold,_,poly,checks⟩','⟨_,ss,high,_,_,fold,_,_,_,_,poly,checks⟩').replace('variable {L','variable {token : ByteArray} {L').replace('Start L v','Start token L v')
    s=re.sub(r'(?<![.\w])(keys|coordinates|primary|Selected|Position|maskLimit)\b',r'JointDomain.\1',s)
    s=re.sub(r'(?<![.\w])(route|laterMix|mixInput|polynomials|earlyPolyAt|terminalAt|middleWeightAt)\b',r'JointDomain.Replay.\1',s)
    s=s.replace('Seed.','JointDomain.Seed.').replace('Input.RootBytes','JointInput.RootBytes').replace('Input.HighBytes','JointInput.HighBytes').replace('Packet.HiddenOK','JointDomain.HiddenOK').replace('Input.LayerFacts','Input.TrialLayerFacts').replace('Reader.Bytes pi','Trial.Bytes L pi').replace('Input.AllVisible (roots.visible bytes) u','∀ k, (roots.visible h.guards k).visible u').replace('roots.unhide bytes vis','roots.unhide h.guards vis')
    s=s.replace('equations rootBytes highBytes','equations rootBytes (by rw [PolyLog.Source,ite_eq_right early]; exact highBytes)').replace('(expand : Front.expand pi = some front) (history : Input.Captured','(history : Input.TrialCaptured')
    s=s.replace(': RowsRecovered L pi := by',''': ∃ b T₀ T₁ T₂, Input.TrialFacts pi L b T₀ T₁ T₂ ∧
      Packed674.Unified.Terminal.Grid.Compact.good Compact.columns Packed674.Unified.Terminal.liveLay
        (hdrView P17B (hdrBytesB front)) (recover (extend (extract T₀))) := by''')
    s=s.replace('refine ⟨front,pick','refine ⟨e,pick').replace('    e,expand,?_,history,f₂,f₁,f₀⟩','    ⟨history,f₂,f₁,f₀⟩,?_⟩')
    src+=s+'''
namespace Packed674.Columns14.TrialEntry
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.UnifiedPot Machine Lvm.Bip
open Lvm6.CompactB
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
attribute [local irreducible] JointDomain.Replay.route JointDomain.price JointDomain.keys
  Compact.eval Front.expand Trial.unpack Trial.verify JointDomain.plans JointDomain.coordinates
theorem rows (vk : Digest) : RowsRecovered JointDomain.Replay.route.events vk := by
  intro L c pi size no clean budget _ _ flag valid accepted logical front unpack expand
  obtain ⟨len,logical',front',a,st,u,initial,last,r,eq,e,unpack',expand',_,hdr,first,second,anchor,
    seeded,view,_,al,walk,_,empty,live,capture,run,stop,history,inputs,_,_,check⟩ :=
    executed valid accepted clean
  have same := Option.some.inj (unpack'.symm.trans unpack)
  subst logical'
  have same := Option.some.inj (expand'.symm.trans expand)
  subst front'
  have uniq : (L.map Prod.fst).Nodup := Classical.byContradiction fun bad => clean (.inl bad)
  obtain ⟨before,buf⟩ := JointChain.first_seed view uniq first second seeded
  let cursor : Packed674.Wire.Cursor :=
    {pi := logical,st,k := Front.packedSize,path := Front.packedSize+13768}
  have start : JointChain.Start _ L (Machine.Chain.virtual logical front) logical front cursor u initial last r eq e :=
    ⟨clean,view,view.version hdr,flag,live,⟨seeded,anchor⟩,by change 0+72 ≤ queryCap; decide,
      before,buf,stop,walk,capture,empty,run,history,check⟩
  obtain ⟨_,pu,ku,_⟩ := BEEP.TrialProof.seed_run seeded anchor
  have slices : JointInput.Slices pi logical := ⟨len,(layout_spec valid unpack expand).2.2⟩
  have bytes := Trial.Run.layout clean run slices start.seed rfl rfl al pu ku
  obtain ⟨roots⟩ := start.roots
  obtain ⟨cost,v,vis,sel⟩ := JointDomain.choose_visible (List.ne_nil_of_mem first) budget (roots.visible start.guards)
  exact start.rows roots bytes inputs (fun bad => no (.inr bad)) size cost sel vis

theorem certified : CertificateR XB.declared6B submission :=
  certificate_of_rows JointDomain.Replay.route.events rows
end Packed674.Columns14.TrialEntry
#print axioms Packed674.Columns14.TrialEntry.certified
'''
    (out/'JointCertified.lean').write_text(src)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--adaptive',action='store_true')
    p.add_argument('cover',type=Path,nargs='?')
    p.add_argument('out',type=Path)
    args=p.parse_args()
    if args.adaptive:
        if args.cover is not None:
            p.error('--adaptive takes only an output directory')
        adaptive(args.out)
    elif args.cover is None:
        p.error('supply a cover or use --adaptive')
    else:
        with args.out.open('w') as f,redirect_stdout(f):
            emit(json.loads(args.cover.read_text()))

"""Generate the BEEP list-bound library and concrete packed layer proofs."""
from pathlib import Path
import subprocess, sys
import re

out = Path('.lake/674work/reuse')
out.mkdir(exist_ok=True)
def source(name, *ranges):
    src = Path('submissions/final/lean/'+name+'.lean').read_text().splitlines()
    return '\n'.join('\n'.join(src[a-1:b]) for a,b in ranges)+'\n'

def write(name, parent, body):
    print(name, len(body.splitlines()), 'lines,',len(re.findall(r'^(?:private )?theorem ',body,re.M)), 'theorems')
    (out/(name+'.lean')).write_text('import '+parent+'\n'+body)

write('PackedRS','CombinedCert',source('BalancedProof7',(2254,2468),(2497,2529),(2564,2611))+
      source('BalancedProof8',(2,1848)))
write('PackedMixture','PackedRS',source('Solution',(4,1391)))
gen = subprocess.check_output([sys.executable,str(Path(__file__).with_name('bands.py'))],text=True)
body = '''namespace Lvm6.Balanced.Adaptive.DensePrefix
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 32768
''' + source('Solution',(1697,1723)) + gen[gen.index('def layer0'):].split('end Packed674.Numerics')[0]
for i, n in enumerate((32,29,29)):
    checks = ', '.join(f'band{i}_{j}_ok' for j in range(n))
    body += f'''
theorem checked{i} : rows{i}.all (fun b => b.check layer{i}) = true := by
  simp only [rows{i},List.all_cons,List.all_nil,{checks},Bool.and_self]

theorem valid{i} : ∀ b ∈ rows{i}, b.mix.Valid layer{i}.n (2^64) layer{i}.d layer{i}.m layer{i}.N layer{i}.loss :=
  fun b hb => RawBand.valid b layer{i} (List.all_eq_true.mp checked{i} b hb)
'''
write('PackedBands','PackedMixture',body+'end Lvm6.Balanced.Adaptive.DensePrefix\n')
write('PackedRecovery','CombinedCert',source('Lvm6WhirTuple',(705,986))+source('CombinedCert',(1907,2047))+
      'end Lvm6.Balanced.Locate\n'+source('CombinedCert',(3097,3495))+r'''
namespace Packed674.Recovery
open Lvm6.Balanced LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Finset

def degree (i : Fin 3) : Nat := if i = 0 then 32773 else if i = 1 then 2051 else 131
def quota (i : Fin 3) : Nat := if i = 0 then 32782 else if i = 1 then 2060 else 140

theorem quota_eq (i : Fin 3) : quota i = degree i + 2 * 4 + 1 := by
  fin_cases i <;> decide

theorem recover {n : Nat} {F ι : Type} [Field F] [DecidableEq F] [Fintype ι]
    (i : Fin 3) (x : Fin n → F) (xs : List (Fin n)) (ok : Fin n → Bool)
    (Q : ι → Fin n → F) (T : ι → Polynomial F) (ht : DegLE (degree i) T)
    (enough : quota i ≤ ((xs.filter ok).toFinset.image x).card) :
    let ys := Select.pick x ok xs (quota i)
    let dom := Select.points x ys (Select.pick_spec x ok xs _ enough).1
    let received := fun k j => Q k (ys.get j)
    (univ \ agree dom T received).card ≤ 4 →
    ∀ k, Solver.decode dom (received k) (degree i) (List.finRange ys.length) = T k := by
  revert enough
  rw [quota_eq]
  intro enough
  exact Select.decode_selected x xs ok (degree i) 4 Q T ht enough

end Packed674.Recovery
''')
wire = '''namespace Lvm6.Balanced.Wire
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CombinedCert
def preOutput (r : XIR) (inp : List Word) : St := semXIR inp.toArray r (initStFinal inp)
''' + source('CombinedCert',(784,784),(789,793)) + '''
end Lvm6.Balanced.Wire
'''
domain = source('CombinedCert',(2056,2763)).replace('open Lvm6.Balanced.Wire (preOutput parse_wf)','open Lvm6.Balanced.Wire (preOutput)\nopen Lvm6.CombinedCert')
domain += '''
abbrev initial := initStFinal
''' + source('CombinedCert',(2767,2769))+'''
  refine ⟨initStFinal_inv x, (initStFinal_size x).symm ▸ Nat.le_add_right _ _, ?_⟩
  intro i hi
  have hlo : Lo parseFinalIR := by
    simp [parseFinalIR,parseFinalPs,Lo,readAt,Prim.dst,regs,rA,rK,rB0,rIsK,rIsSz,rLen,
      rT,rSzLo,rSzHi,rIsB]
  rw [initial,initStFinal,hframe _ _ _ hlo i hi,initSt_M]
''' + source('CombinedCert',(2779,2810))+'''
end Lvm6.Balanced.DomainLog
'''
write('PackedDomainLog','CombinedCert\nimport PackedDraw',wire+domain)

# Work over all independent Word-valued maps, before transport to the oracle.
marked = '''namespace Lvm6.Balanced.Adaptive.DensePruning
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
open DensePrefix
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
noncomputable section

def domainSize (l : Fin 3) : Nat := if l = 0 then 8388608 else if l = 1 then 4194304 else 2359296
abbrev Position (l : Fin 3) := Fin (domainSize l)
def agreement (l : Fin 3) : Nat := if l = 0 then 139937 else if l = 1 then 11748 else 1089
''' + source('BalancedProof1',(590,590),(1353,1361)) + source('Solution',(1410,1479),
    (1516,1543))+'''
  · fin_cases l <;> norm_num [power, Packed674.Recovery.degree, allowance]
''' + source('Solution',(1548,1551),(1585,1649),(1690,1694),(1725,1744))+'''
def packedCovers : ∀ l, LayerCover l :=
  allLayerCovers (layerCover 0 rows0 covered0 checked0)
    (layerCover 1 rows1 covered1 checked1) (layerCover 2 rows2 covered2 checked2)

theorem marked [Fintype Word] (hw : Fintype.card Word = 2^64) (l : Fin 3) :
    (univ.filter (fun x : Position l → Word => MarkedFamily x)).card * 2^256 ≤
      Fintype.card (Position l → Word) := by
  let C := packedCovers
  suffices bound : (univ.filter (Witnessed l)).card * 2^256 ≤
      Fintype.card (Position l → Word) by
    refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) bound
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.witnessed⟩
''' + source('Solution',(1657,1663))+'''
def wordEquiv : Word ≃ Fin (2^64) := ⟨BitVec.toFin,BitVec.ofFin,fun _ => rfl,fun _ => rfl⟩
local instance : Fintype Word := Fintype.ofEquiv _ wordEquiv.symm

theorem marked64 (l : Fin 3) :
    (univ.filter (fun x : Position l → Word => MarkedFamily x)).card * 2^256 ≤
      Fintype.card (Position l → Word) :=
  marked ((Fintype.card_congr wordEquiv).trans (Fintype.card_fin _)) l

end
end Lvm6.Balanced.Adaptive.DensePruning
'''
marked = (marked.replace('2^Roots.height l','domainSize l')
          .replace('Samples.degree','Packed674.Recovery.degree')
          .replace('then 19 else','then 17 else').replace('then 8 else','then 7 else').replace('then 44 else','then 50 else').replace('else 110','else 114'))
write('PackedMarked','PackedBands\nimport PackedRecovery',marked)

# Extend the count to four positions per oracle answer and partial logs.
digest = source('CombinedCert',(17529,17536))+'''
open Adaptive.DensePruning
''' + source('CombinedCert',(17040,17040),(17048,17058),(17206,17207),(17537,17613))+'''
def positions (l : Fin 3) : Hidden l [] ≃ Position l where
  toFun i := i.val
  invFun i := ⟨i,rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

def iid (l : Fin 3) : (HiddenGroup l [] → Digest) ≃ (Position l → Word) :=
  (digestCompletion l []).trans ((positions l).arrowCongr wordEquiv.symm)

theorem iid_apply (l : Fin 3) (a : HiddenGroup l [] → Digest) (i : Position l) :
    (iid l a i).toNat =
    Packed674.Layer.little ⟨(a (hiddenSplit l [] ((positions l).symm i)).1).toArray⟩
      (8*(i.val%4)) 8 := by
  rw [Packed674.Layer.little_eq _ _ (by omega)]
  exact digestCompletion_apply a ((positions l).symm i)

local instance : Fintype Word := Fintype.ofEquiv _ wordEquiv.symm

theorem marked_digest (l : Fin 3) :
    (univ.filter (fun a => MarkedFamily (iid l a))).card * 2^256 ≤
      Fintype.card (HiddenGroup l [] → Digest) := by
  let e := Equiv.subtypeEquiv (iid l)
    (p := fun a => MarkedFamily (iid l a)) (q := fun w => MarkedFamily w) (fun _ => Iff.rfl)
  rw [← Fintype.card_subtype,Fintype.card_congr e,Fintype.card_congr (iid l)]
  simpa only [Fintype.card_subtype] using marked64 l

theorem repeated_digest (l : Fin 3) :
    (univ.filter (fun a => Repeats 16 (iid l a))).card * 2^288 ≤
      Fintype.card (HiddenGroup l [] → Digest) := by
  have hw : Fintype.card Word = 2^64 :=
    (Fintype.card_congr wordEquiv).trans (Fintype.card_fin _)
  have h := repeat_16 (domainSize l) (by fin_cases l <;> decide) Word hw
  let e := Equiv.subtypeEquiv (iid l)
    (p := fun a => Repeats 16 (iid l a)) (q := fun w => Repeats 16 w) (fun _ => Iff.rfl)
  rw [← Fintype.card_subtype,Fintype.card_congr e,Fintype.card_congr (iid l),
    Fintype.card_fun]
  change _ ≤ Fintype.card Word ^ Fintype.card (Fin (domainSize l))
  rw [Fintype.card_fin]
  exact h

private theorem add_bad {m r t n : Nat} (a : m * 2^256 ≤ n) (b : r * 2^288 ≤ n)
    (h : t ≤ m+r) : t * 2^255 ≤ n := by
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2)
  rw [Nat.mul_assoc, show (2:Nat)^255 * 2 = 2^256 by decide, Nat.mul_two]
  exact (Nat.mul_le_mul_right _ h).trans (by
    rw [Nat.add_mul]
    exact Nat.add_le_add a ((Nat.mul_le_mul_left r (by decide : (2:Nat)^256 ≤ 2^288)).trans b))

theorem bad_domain (l : Fin 3) :
    (univ.filter (fun a => MarkedFamily (iid l a) ∨ Repeats 16 (iid l a))).card * 2^255 ≤
      Fintype.card (HiddenGroup l [] → Digest) := by
  rw [Finset.filter_or]
  have h := Finset.card_union_le
    (univ.filter (fun a => MarkedFamily (iid l a)))
    (univ.filter (fun a => Repeats 16 (iid l a)))
  have a := marked_digest l
  have b := repeated_digest l
  exact add_bad a b h

theorem separate_keys {l k : Fin 3} {L : Log} (g : HiddenGroup l L) (h : HiddenGroup k L)
    (eq : hiddenKey g = hiddenKey h) : l = k := by
  have e := congrArg (fun q : ByteArray => (packBytes q.data.toList).getD 0 0) eq
  unfold hiddenKey at e
  rw [(DomainLog.request_words _ _).1,(DomainLog.request_words _ _).1] at e
  fin_cases l <;> fin_cases k <;> first | rfl | exact absurd e (by decide)

end
end Lvm6.Balanced.LatePoint
'''
write('PackedDigest','PackedMarked\nimport DomainBridge',
      digest.replace('2^Roots.height l','domainSize l'))

joint = '''namespace Lvm6.Balanced.LatePoint
open RecursionFast Finset Adaptive.DensePruning
open scoped Classical
noncomputable section
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
abbrev Block (l : Fin 3) (L : Log) := HiddenGroup l L → Digest
''' + source('CombinedCert',(17766,17766),(19311,19313),(19317,19330)).replace(
    'theorem triple_count','theorem triple_count (bits : Nat)').replace('2^288','2^bits') + '''
def markedSet (l : Fin 3) : Finset (Block l []) := univ.filter fun a => MarkedFamily (iid l a)
def repeatedSet (l : Fin 3) : Finset (Block l []) := univ.filter fun a => Repeats 16 (iid l a)
def markedAny := three [] (markedSet 0) (markedSet 1) (markedSet 2)
def repeatedAny := three [] (repeatedSet 0) (repeatedSet 1) (repeatedSet 2)

private theorem add_joint {m r t n : Nat} (a : m * 2^256 ≤ 3*n) (b : r * 2^288 ≤ 3*n)
    (h : t ≤ m+r) : t * 2^288 ≤ (3 * 2^32 + 3) * n := by
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [Nat.add_mul,Nat.add_mul]
  apply Nat.add_le_add _ b
  rw [show (2:Nat)^288 = 2^256 * 2^32 by decide, ← Nat.mul_assoc,
    Nat.mul_right_comm 3 (2^32) n]
  exact Nat.mul_le_mul_right _ a

theorem markedSet_bound (l : Fin 3) :
    (markedSet l).card * 2^256 ≤ Fintype.card (Block l []) := marked_digest l

theorem repeatedSet_bound (l : Fin 3) :
    (repeatedSet l).card * 2^288 ≤ Fintype.card (Block l []) := repeated_digest l

private theorem combine (L : Log) (a b : Finset (Completion L))
    (ha : a.card * 2^256 ≤ 3 * Fintype.card (Completion L))
    (hb : b.card * 2^288 ≤ 3 * Fintype.card (Completion L)) :
    (a ∪ b).card * 2^288 ≤ (3 * 2^32 + 3) * Fintype.card (Completion L) :=
  add_joint ha hb (card_union_le a b)

theorem joint :
    (three [] (markedSet 0) (markedSet 1) (markedSet 2) ∪ three [] (repeatedSet 0) (repeatedSet 1) (repeatedSet 2)).card * 2^288 ≤
      (3 * 2^32 + 3) * Fintype.card (Completion []) :=
  combine [] (three [] (markedSet 0) (markedSet 1) (markedSet 2))
     (three [] (repeatedSet 0) (repeatedSet 1) (repeatedSet 2))
     (triple_count 256 [] _ _ _ (markedSet_bound 0) (markedSet_bound 1) (markedSet_bound 2))
     (triple_count 288 [] _ _ _ (repeatedSet_bound 0) (repeatedSet_bound 1) (repeatedSet_bound 2))

end
end Lvm6.Balanced.LatePoint
'''
write('PackedJoint','PackedDigest',joint)

# Reuse #901's XIR polynomial solver with all 32 limbs on every layer.
# Its input contract is the concrete memory layout, independent of how
# the packed Merkle scan selects a batch of distinct coordinates.
rows = source('CombinedCert',(5499,5509)) + '''
def quota := Packed674.Recovery.quota
''' + source('CombinedCert',(5512,5512),(5890,5891)) + '''
end Lvm6.Balanced.Rows
'''
horner = source('CombinedCert',(6602,6609)) + '''
def rounds (_ : Fin 3) : Nat := 4
def terms (l : Fin 3) := Packed674.Recovery.degree l + 1
''' + source('CombinedCert',(6615,6641),(6649,6693),(6705,6762),(6772,6772))
samples = source('CombinedCert',(6963,6964)) + '''
open Rows (quota)
open LeanVM.Parameters
def width (_ : Fin 3) : Nat := 32
def degree := Packed674.Recovery.degree
''' + source('CombinedCert',(6974,6976),(6983,7006),(7331,7338),(7385,7385)).replace('l = 0 ∨ k%2','k%2').replace('def project (l ', 'def project (_l ') + '''
end Lvm6.Balanced.Samples
'''
core = source('CombinedCert',(7411,8753)) + '''
    {m : Nat} (dom : Fin m ↪ K) (hm : m = quota l)
    (hx : ∀ i : Fin m, dom i = rdK s.M (Rows.coords + i.val))
    (k : Nat) (hk : k < Samples.width l) :
''' + source('CombinedCert',(8756,8804)).replace('(Samples.domain h)','dom').replace('ys.length','m').replace('h.1','hm').replace('exact eq _ hl (bound i).1','exact (hx i).trans (eq _ hl (bound i).1)').replace('2229533240826','8424689845984')
write('PackedSolver','PackedRecovery',rows+horner+samples+core)
division = '''
namespace Lvm6.Balanced.Samples
theorem count_eq (l : Fin 3) : Rows.quota l = degree l + 2 * RowFold.rounds l + 1 :=
  Packed674.Recovery.quota_eq l
end Lvm6.Balanced.Samples
''' + source('CombinedCert',(8806,9007),(9043,9680))
write('PackedDivision','PackedSolver',division)

# The outer loop runs all 32 limbs and copies each quotient before reusing
# the polynomial banks. Its input is stable below the first bank.
columns = source('CombinedCert',(9756,10064)).replace('2229582867954','8424864461290').replace('43866','38310').replace('degree width extDomain received','degree width')
columns += '''
variable {l : Fin 3} {M : Mem}
structure Inputs (l : Fin 3) (M : Mem) (P : Nat → K[X]) : Prop where
  data : ∃ dom : Fin (Rows.quota l) ↪ K,
    (∀ i, dom i = rdK M (Rows.coords + i.val)) ∧
    ∀ k < width l, (P k).natDegree ≤ degree l ∧
      (Finset.univ.filter fun i => (P k).eval (dom i) ≠ Samples.sample l M k i.val).card ≤ 4

theorem batch_again {N : Mem} {P : Nat → K[X]} (h : Inputs l M P)
    (he : ∀ z, regs ≤ z → z < bank false → rd N z = rd M z) : Inputs l N P := by
  obtain ⟨dom,hx,hs⟩ := h.data
  have hb := (layout l).2.1
  unfold Samples.stop at hb
  refine ⟨dom,?_,?_⟩
  · intro i
    have hu := i.isLt.trans_le (Rows.quota_bound l)
    have hc : Rows.coords+65554 < bank false := by decide
    rw [hx,rdK,rdK,he _ (Nat.le_add_right_of_le (by decide)) (by omega)]
  · intro k hk
    have eq (i : Fin (Rows.quota l)) :
        Samples.sample l N k i.val = Samples.sample l M k i.val := by
      have ht := Samples.start_mono l i.isLt
      rw [Samples.start_step] at ht
      have hl : regs ≤ Samples.start l i.val := Nat.le_add_right_of_le (by decide)
      unfold Samples.sample rdK
      rw [he _ (by omega) (by omega)]
    simp_rw [eq]
    exact hs k hk
'''
columns += source('CombinedCert',(10068,10083)) + '''
    (P : Nat → K[X]) (h : Inputs l s.M P)
''' + source('CombinedCert',(10087,10094)) + '''
  obtain ⟨dom,hx,hh⟩ := h.data
  obtain ⟨ha,hr,hf⟩ := lane_sem l k hk I s hs hz dom rfl hx (P k) (hh k hk).1 (hh k hk).2
  simp only [lane,semXIR_seq] at ha hr hf
''' + source('CombinedCert',(10096,10162)) + '''
    (P : Nat → K[X]) (h : Inputs l M P)
''' + source('CombinedCert',(10166,10169),(10171,10197)) + '''
    (P : Nat → K[X]) (h : Inputs l s.M P) :
''' + source('CombinedCert',(10201,10207)) + '\nend Lvm6.Balanced.Decoder\n'
columns = columns.replace('∀ hi : i < width l','∀ _hi : i < width l').replace('Fin (2^rounds l) → Polynomial E2','Nat → K[X]').replace('target l P k hk','P k').replace('target l P i hi','P i').replace('batch P ht miss','P batch').replace('hz h P ht miss','hz P h')
write('PackedColumns','PackedLane',columns)

# Complete just the finite set of domain keys, with one digest per
# four coordinates. The packed proof keeps the digest blocks intact.
table = source('CombinedCert', (18703,18788)) + '''
namespace Lvm6.Balanced.PackedTable
open RecursionFast Lvm.X Finset LatePoint Table Adaptive.DensePruning
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section
''' + source('CombinedCert',(18866,18877),(19028,19065)).replace('2^Roots.height l','domainSize l') + '''
def toBlocks (L : Log) : (Missing L → Digest) ≃ Completion L where
  toFun v := (fun i => v (.inl i), fun i => v (.inr (.inl i)), fun i => v (.inr (.inr i)))
  invFun z := Sum.elim z.1 (Sum.elim z.2.1 z.2.2)
  left_inv v := by funext i; rcases i with a|a|a <;> rfl
  right_inv z := rfl
''' + source('CombinedCert',(19085,19133)) + '''
end
end Lvm6.Balanced.PackedTable
'''
write('PackedTable','PackedJoint',table)

# Deduplicate the 64-bit coordinates before retaining a position.
# Register 186 is crSep on #674 and must survive the selection pass.
retain = source('CombinedCert',(5499,5503),(5513,5876),(5878,5879),
                (5881,5887),(5893,5901),(5915,5953))
retain = re.sub(r'\b186\b','187',retain)
retain += 'open Adaptive.DensePruning\n' + source('CombinedCert',(5954,5967)).replace(
    '2^height l','domainSize l') + 'end Lvm6.Balanced.Rows\n'
write('PackedRetain','PackedSolver\nimport PackedMarked',retain)

# The logical cursor is 195. The ragged reader uses crP for the
# physical path, so the eligibility check restores crP before retain.
scan = source('CombinedCert',(5366,5367),(5369,5371)) + '''
open Adaptive.DensePruning
def cursor : Nat := 195
''' + source('CombinedCert',(5385,5391),(5415,5434)).replace(
    '.seq (gather l) (.seq takeRow advance)', '.seq takeRow advance') + '''
theorem scan_run (I : Array Word) (l : Fin 3)
    (a : XIR) (ha : WF a) (hc : ¬ Writes a crP)
    (P : Nat → Mem → Prop) (stable : Stable P)
    (consume : ∀ j (v : St), j < domainSize l → Inv v.M → P j v.M → rd v.M crP = toWord j →
      P (j+1) (semXIR I a v).M)
''' + source('CombinedCert',(5443,5445),(5447,5470)) + '''
    rw [step,semXIR_seq]
    have hnext := consume j w hj hi hp hpos
''' + source('CombinedCert',(5488,5497)).replace('I a v','I a w').replace('I ha hv','I ha hi').replace(
    'I _ v ha hv','I _ w ha hi').replace('hvj','hpos')
scan = scan.replace('(crTape c π L)','I').replace('crP','cursor').replace('2^height l','domainSize l')
scan += '''
namespace Lvm6.Balanced.Rows
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB Adaptive.DensePruning
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

def SafeProbe (a : XIR) := WF a ∧ NoLoopT a ∧ hasOut a = false ∧
  ¬ Writes a 196 ∧ ¬ Writes a cursor

def collect (l : Fin 3) (test : XIR) : XIR := .seq resetRows (scanRows l (acceptRow l test))

theorem accept_safe (l : Fin 3) {test : XIR} (h : SafeProbe test) :
    SafeProbe (acceptRow l test) ∧ sizeIR (acceptRow l test) = sizeIR test+63 ∧
    ∀ t, cost (acceptRow l test) t = cost test t + 47 + 10*quota l := by
  obtain ⟨hw,hn,ho,hc,hp⟩ := h
  obtain ⟨aw,an,ao,ac,_,az,at'⟩ := retain_static l
  have ap : ¬ Writes (retain l) cursor := by
    simp +decide [retain,seek,seekInit,seekBody,room,save,savePrep,Writes,Prim.dst,cursor]
  simp [acceptRow,SafeProbe,WF,NoLoopT,hasOut,Writes,sizeIR,cost,blkSteps,hw,hn,ho,hc,hp,
    aw,an,ao,ac,ap,az,at']
  intro t; omega

variable {l : Fin 3} (x : Fin (domainSize l) → Word) (ok : Fin (domainSize l) → Bool)
def ProbeOk (I : Array Word) (M : Mem) (test : XIR) : Prop :=
  ∀ (i : Fin (domainSize l)) (v : St), Inv v.M → Outside M v.M → rd v.M cursor = toWord i.val →
    let u := semXIR I test v
    rd u.M 209 = rd v.M 209 ∧ (∀ k, regs ≤ k → rd u.M k = rd v.M k) ∧
    (rd u.M 208 ≠ 0 ↔ ok i = true) ∧ (ok i = true → rd u.M 187 = x i) ∧ rd u.M crP = toWord i.val

''' + source('CombinedCert',(5978,5983)) + '''
theorem accept_sem (I : Array Word) (M : Mem)
    (hz : XB.mem6B ≤ M.size) {test : XIR} (safe : SafeProbe test) (good : ProbeOk x ok I M test)
    (j : Nat) (v : St) (hj : j < domainSize l) (hv : Inv v.M) (h : Collected x ok M j v.M)
    (hp : rd v.M cursor = toWord j) :
''' + source('CombinedCert',(5988,5994),(5997,6012)).replace(
    '⟨he,hf,hb,hx⟩ := good i v hv h.1 hp ho','⟨he,hf,hb,hx,hpos⟩ := good i v hv h.1 hp') + '''
theorem collect_run (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {test : XIR} (safe : SafeProbe test) (good : ProbeOk x ok I s.M test) :
    let v := semXIR I (collect l test) s
    Inv v.M ∧ Outside s.M v.M ∧ Stores x v.M (Select.pick x ok (List.finRange _) (quota l)) := by
''' + source('CombinedCert',(6022,6027)) + '''
  obtain ⟨hw,_,_,_,hc'⟩ := (accept_safe l safe).1
  obtain ⟨hv,⟨hout,hstore⟩,_⟩ := scan_run I l _ hw hc'
    _ (collected_stable x ok s.M) (accept_sem x ok I s.M hz safe good) u hu h0
''' + source('CombinedCert',(6040,6044))
write('PackedCollect','PackedRetain',scan.replace('2^height l','domainSize l'))

# The visible-coordinate flag and the word avoid the cutoff register.
coord = source('CombinedCert',(5499,5503)) + 'open Adaptive.DensePruning\n' + source(
    'CombinedCert',(5151,5152),(5265,5270),(5273,5296)) + '''
  have hsmall := hj.trans_le (show domainSize l ≤ 2^23 by fin_cases l <;> decide)
''' + source('CombinedCert',(5299,5312)) + 'end Lvm6.Balanced.Rows\n'
coord = coord.replace('2^height l','domainSize l')
coord = re.sub(r'\b187\b','192',coord)
coord = re.sub(r'\b186\b','187',coord)
write('PackedCoordinate','PackedCollect\nimport PackedDomainLog',coord)

# All three commitments expose 16 quadratic lanes. Keep the four
# challenge pairs above the three headers and below the Horner table.
fold = source('CombinedCert',(6256,6353)) + '''
def source (_l : Fin 3) (j b : Nat) : Option Nat :=
  if j < 16 then some (2*j+b) else none
''' + source('CombinedCert',(6366,6496),(6498,6503),(6541,6547),(6574,6574),
    (6579,6580),(6612,6613),(6642,6647),(6694,6704),(6763,6775),(6778,6806))
fold = (fold.replace('2^20 + 24*l.val','2^20 + 64 + 24*l.val')
    .replace('  unfold Rows.lanes\n','').replace('Rows.lanes l','32')
    .replace('    have := (Rows.lane_bound l).1\n','')
    .replace('unfold rounds at hk; split at hk <;> omega','unfold rounds at hk; omega')
    .replace('open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V Lvm6.CompactB','open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB'))
write('PackedRowCheck','PackedSolver',fold+'end Lvm6.Balanced.RowFold\n')
pull = source('CombinedCert',(4955,4956),(4958,4960),(4966,4969),(4987,5012),(5154,5163))
write('PackedPull','PackedCoordinate',pull+'end Lvm6.Balanced.Rows\n')

"""Optional pass after diagonal.py for aligned constant-column runs.

For a fixed column the sum over the free low row bits is one (fixed_eq).
Both cases use the prepared degree-zero column table or a diagonal suffix
and factor out the coefficient and common high coordinates. Sorting by
score improves locality only. The proof checks equality of full keys.

On candidate 19 this formed 234 node and 236 leaf groups. An isolated
alternating-order diagnostic matched all 17 synthetic evaluations and
won 16 of them (paired median 17.463 ms to 16.784 ms). These are CPU
measurements for the paired kernel alone under concurrent load.
"""

from pathlib import Path
import sys


def fixedrows(stage):
    path = Path(stage) / "lean" / "SparseDiagonal.lean"
    source = path.read_text()

    def section(start, end, replacement):
        nonlocal source
        before, tail = source.split(start)
        _, after = tail.split(end)
        source = before + replacement + end + after

    source = source.replace("abbrev Key := Nat × Nat × Nat × Nat",
                            "abbrev Key := Nat × Nat × Nat × Nat × FE2 × Nat")
    section("def packed (", "theorem packed_eq", """def score (k : Key) : Nat :=
  k.1 + 8*(k.2.2.2.2.2 + 2*(k.2.1 + 4*(k.2.2.1 + 512*k.2.2.2.1)))

def packed (vs : List Item) : List Block :=
  bucket (vs.mergeSort fun x y => decide (score x.1 ≤ score y.1))

""")
    section("def admissible (", "def cross (", """/-- Also accept constant-column runs. Their row marginal is one. -/
def useRun (r : SRunF) : Bool :=
  decide (r.p = 0 ∧ r.R ≤ 1 ∧ r.n ≤ 4) &&
    (base r).all fun a => decide (a.2.2.1 % 2^r.n = 0 ∧ (r.R = 0 ∨ a.2.2.2 % 2^r.n = 0))

def item (k R : Nat) (a : Q4) : Item :=
  let x := a.2.2.1 / 2^k
  let l := if R = 0 then 0 else k
  let y := a.2.2.2 / 2^l
  let d := 2^(11-k)
  let e := 2^(11-l)
  ((k,a.2.1,x / d,y / e,a.1,R),(x % d,y % e))

""")
    section("def weight (", "private theorem eq_add", """def choose (t zero : Tab) (key : Key) : Tab :=
  if key.2.2.2.2.2 = 0 then ⟨t.x,zero.y,1⟩ else t

def weight (m b : List FE2) (fa : Nat → FE2) (mh bh : Array FE2) (t : Tab) (key : Key) : FE2 :=
  m2B (m2B (fa key.2.1) (mul1 key.2.2.2.2.1 t.scale))
    (m2B (cubeAt (m.drop 11) mh key.2.2.1) (cubeAt (b.drop 11) bh key.2.2.2.1))

def loTerm (t : Tab) (p : Low) : U6 :=
  multiplyGatherFactors (t.x.getD p.1 defaultGF) (t.y.getD p.2 defaultGF)

def term (m b : List FE2) (fa : Nat → FE2) (v : Item) : FE2 :=
  let t := choose (tile m b v.1.1) (tile m b 0) v.1
  weight m b fa (kerF (m.drop 11)) (kerF (b.drop 11)) t v.1 * (loTerm t v.2).fin

def diag (k R : Nat) (a : Q4) : List Q4 :=
  (List.range (2^k)).map fun j => (a.1,a.2.1,a.2.2.1+j,a.2.2.2+R*j)

""")
    section("theorem term_eq (", "def splitRuns :", """theorem term_eq (m b : List FE2) (fa : Nat → FE2) (hm : 11 ≤ m.length) (hb : 11 ≤ b.length)
    (k : Nat) (hk : k ≤ 11) (a : Q4) (ha : a.2.2.1 % 2^k = 0 ∧ a.2.2.2 % 2^k = 0) :
    term m b fa (item k 1 a) = ((diag k 1 a).map (qv fa (eqAtF m) (eqAtF b))).sum := by
  have mt : (m.take k).length = k := by simp; omega
  have bt : (b.take k).length = k := by simp; omega
  have h := congrArg Prod.fst (wPre_eq (m.take k) (b.take k) (2 ^ k) (mt.trans bt.symm) (by rw [mt]))
  simp only [term,tile,weight,item,loTerm,choose,mul1_eq,show (1:Nat) ≠ 0 by decide,↓reduceIte,m2B_eq,Lvm.Typed.KT.m2_eq,cubeAt_ker,low_eq _ _ _ hk hm,
    low_eq _ _ _ hk hb,multiplyGatherFactors_eq,fin_m2U_eq,cross,wPreH_eq,h,diag,List.map_map]
  simp only [← List.sum_map_mul_left,← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
  have hj' := List.mem_range.mp hj
  simp only [Function.comp_apply,qv,one_mul,eq_add m _ j k hm hk ha.1 hj',
    eq_add b _ j k hb hk ha.2 hj']
  ring


theorem fixed_eq (m b : List FE2) (fa : Nat → FE2) (hm : 11 ≤ m.length) (hb : 11 ≤ b.length)
    (k : Nat) (hk : k ≤ 11) (a : Q4) (hx : a.2.2.1 % 2^k = 0) :
    term m b fa (item k 0 a) = ((diag k 0 a).map (qv fa (eqAtF m) (eqAtF b))).sum := by
  have mt : (m.take k).length = k := by simp; omega
  have h : ((List.range (2^k)).map (eqAtF (m.take k))).sum = 1 := by
    rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
    simpa only [mt] using Lvm6.sum_eqAtF (m.take k)
  simp only [term,tile,weight,item,loTerm,choose,mul1_eq,↓reduceIte,m2B_eq,Lvm.Typed.KT.m2_eq,
    cubeAt_ker,low_eq _ _ _ hk hm,low_eq _ _ _ (Nat.zero_le 11) hb,
    multiplyGatherFactors_eq,fin_m2U_eq,diag,List.map_map]
  conv_lhs => rw [← one_mul (M := FE2) (_ * _),← h,← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
  have hj' := List.mem_range.mp hj
  simp only [Function.comp_apply,qv,zero_mul,add_zero,eq_add m _ j k hm hk hx hj',
    Nat.sub_zero,List.drop_zero,pow_zero,Nat.div_one]
  rw [← eq_ysplit b 11 a.2.2.2 hb,h]
  ring

theorem run_eq (r : SRunF) (hr : useRun r = true) (m b : List FE2) (fa : Nat → FE2)
    (hm : 11 ≤ m.length) (hb : 11 ≤ b.length) :
    (((base r).map (item r.n r.R)).map (term m b fa)).sum =
      (r.ents.map (qv fa (eqAtF m) (eqAtF b))).sum := by
  simp only [useRun,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hr
  obtain ⟨⟨hp,hR,hk⟩,h⟩ := hr
  have he : r.ents = (base r).flatMap (diag r.n r.R) := by
    simp only [SRunF.ents,SRun.ents,base,List.flatMap_assoc,List.flatMap_map,
      diag,SRunF.toSRun,hp,pow_zero,one_mul]
  rw [he,sum_map_flatMapF,List.map_map]
  refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
  have he := h a ha
  simp only [Function.comp_apply]
  rcases Nat.eq_zero_or_pos r.R with hz|hz
  · rw [hz]; exact fixed_eq m b fa hm hb r.n (by omega) a he.1
  · rw [show r.R = 1 by omega]; exact term_eq m b fa hm hb r.n (by omega) a ⟨he.1,he.2.resolve_left (by omega)⟩

""")
    for old, new in (
        ("Fin 4", "Fin 5"),
        ("i.val+1", "i.val"),
        ("if h : 0 < k ∧ k - 1 < ts.size then ts[k-1]", "if h : k < ts.size then ts[k]"),
        ("simp [tables,Nat.sub_add_cancel h.1]", "simp [tables]"),
        ("(item r.n)", "(item r.n r.R)"),
        ("let t := select m b ts z.1.1",
         "let t := choose (select m b ts z.1.1) (select m b ts 0) z.1"),
    ):
        if old not in source:
            raise ValueError(f"missing SparseDiagonal source: {old!r}")
        source = source.replace(old, new)
    path.write_text(source)


if __name__ == "__main__":
    fixedrows(sys.argv[1])

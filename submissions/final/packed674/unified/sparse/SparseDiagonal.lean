import Lvm6VPhiInner4

/- On an aligned unit diagonal, the low k row and column bits both
range over j. Their combined equality weight is the same scalar for
every entry with that length. Split both suffixes at the existing
11-bit boundary and group terms with identical high coordinates
and selector. Each group needs one high weight and one dot product.

The merge sort is only for locality. Correctness uses its permutation
theorem and checked equality of adjacent keys. All other runs stay
in the original strided evaluator. -/
namespace Lvm6.V.Diagonal
open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop
set_option autoImplicit false
set_option maxHeartbeats 600000

abbrev Key := Nat × Nat × Nat × Nat
abbrev Low := Nat × Nat
abbrev Item := Key × Low
abbrev Block := Key × List Low

def insert (v : Item) : List Block → List Block
  | [] => [(v.1,[v.2])]
  | (key,ts)::bs => if v.1 = key then (key,v.2::ts)::bs else (v.1,[v.2])::(key,ts)::bs

def bucket : List Item → List Block
  | [] => []
  | v::vs => insert v (bucket vs)

def expand (b : Block) : List Item := b.2.map fun p => (b.1,p)

theorem bucket_eq (vs : List Item) : (bucket vs).flatMap expand = vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [bucket]
    generalize bucket vs = bs at ih ⊢
    obtain ⟨k,z⟩ := v
    cases bs with
    | nil => simp [insert,expand] at ih ⊢; exact ih
    | cons b bs =>
      obtain ⟨key,ts⟩ := b
      rw [← ih]
      by_cases h : k = key <;> simp [insert,expand,h]

def packed (vs : List Item) : List Block :=
  bucket (vs.mergeSort fun x y => decide (x.1 ≤ y.1))

theorem packed_eq (vs : List Item) (f : Item → FE2) :
    (((packed vs).flatMap expand).map f).sum = (vs.map f).sum := by
  rw [packed,bucket_eq]
  exact ((List.mergeSort_perm _ _).map f).sum_eq

def base (r : SRunF) : List Q4 :=
  r.toSRun.grp.toList.flatMap fun g => g.2.toList.map fun a => (a.1,a.2.1,a.2.2,g.1)

def admissible (k : Nat) (a : Q4) : Prop :=
  a.1 = 1 ∧ a.2.2.1 % 2^k = 0 ∧ a.2.2.2 % 2^k = 0

/-- Restrict table construction to the four common diagonal lengths.
Both endpoints are checked before shifting their low bits away. -/
def useRun (r : SRunF) : Bool :=
  decide (r.p = 0 ∧ r.R = 1 ∧ 1 ≤ r.n ∧ r.n ≤ 4) &&
    (base r).all fun a => decide (a.1 = 1 ∧ a.2.2.1 % 2^r.n = 0 ∧ a.2.2.2 % 2^r.n = 0)

def item (k : Nat) (a : Q4) : Item :=
  let x := a.2.2.1 / 2^k
  let y := a.2.2.2 / 2^k
  let d := 2^(11-k)
  ((k,a.2.1,x / d,y / d),(x % d,y % d))

def cross (m b : List FE2) (k : Nat) : FE2 :=
  (wPreH (hzip (m.take k) (b.take k)) (2 ^ k)).1

def lowTable (r : List FE2) (k : Nat) : Array GatherFactor :=
  let w := kerF ((r.drop k).take (11-k))
  prepareGather (2^(11-k)) fun j => w.getD j 0

structure Tab where
  x : Array GatherFactor
  y : Array GatherFactor
  scale : FE2

def tile (m b : List FE2) (k : Nat) : Tab :=
  ⟨lowTable m k, lowTable b k, cross m b k⟩

def tables (m b : List FE2) : Array Tab :=
  Array.ofFn fun i : Fin 4 => tile m b (i.val+1)

def select (m b : List FE2) (ts : Array Tab) (k : Nat) : Tab :=
  if h : 0 < k ∧ k - 1 < ts.size then ts[k-1] else tile m b k

theorem select_eq (m b : List FE2) (k : Nat) :
    select m b (tables m b) k = tile m b k := by
  rw [select]
  split
  · rename_i h
    simp [tables,Nat.sub_add_cancel h.1]
  · rfl

theorem low_eq (r : List FE2) (k j : Nat) (hk : k ≤ 11) (hr : 11 ≤ r.length) :
    (lowTable r k).getD (j % 2^(11-k)) defaultGF =
      prepareGatherFactor (eqAtF ((r.drop k).take (11-k)) (j % 2^(11-k))) := by
  have hj : j % 2^(11-k) < 2^(11-k) := Nat.mod_lt _ (by positivity)
  have hl : ((r.drop k).take (11-k)).length = 11-k := by simp; omega
  rw [lowTable,prepareGather_eq_ofFn,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
    dite_eq_left hj,Option.getD_some,kerF_getD _ _ (by rw [hl]; exact hj)]

def weight (m b : List FE2) (fa : Nat → FE2) (mh bh : Array FE2) (t : Tab) (key : Key) : FE2 :=
  m2B (m2B (fa key.2.1) t.scale)
    (m2B (cubeAt (m.drop 11) mh key.2.2.1) (cubeAt (b.drop 11) bh key.2.2.2))

def loTerm (t : Tab) (p : Low) : U6 :=
  multiplyGatherFactors (t.x.getD p.1 defaultGF) (t.y.getD p.2 defaultGF)

def term (m b : List FE2) (fa : Nat → FE2) (v : Item) : FE2 :=
  let t := tile m b v.1.1
  weight m b fa (kerF (m.drop 11)) (kerF (b.drop 11)) t v.1 * (loTerm t v.2).fin

def diag (k : Nat) (a : Q4) : List Q4 :=
  (List.range (2^k)).map fun j => (a.1,a.2.1,a.2.2.1+j,a.2.2.2+j)

private theorem eq_add (r : List FE2) (x j k : Nat) (h : 11 ≤ r.length)
    (hk : k ≤ 11) (hx : x % 2^k = 0) (hj : j < 2^k) :
    eqAtF r (x+j) = eqAtF (r.take k) j *
      (eqAtF ((r.drop k).take (11-k)) (x / 2^k % 2^(11-k)) *
       eqAtF (r.drop 11) (x / 2^k / 2^(11-k))) := by
  have e : x+j = j+2^k*(x / 2^k) := by
    have := Nat.mod_add_div x (2^k)
    omega
  rw [e,eq_split r _ _ _ (by omega) hj,← eq_ysplit (r.drop k) (11-k) _ (by simp; omega),
    List.drop_drop, Nat.add_sub_of_le hk]

theorem term_eq (m b : List FE2) (fa : Nat → FE2) (hm : 11 ≤ m.length) (hb : 11 ≤ b.length)
    (k : Nat) (hk : k ≤ 11) (a : Q4) (ha : admissible k a) :
    term m b fa (item k a) = ((diag k a).map (qv fa (eqAtF m) (eqAtF b))).sum := by
  have mt : (m.take k).length = k := by simp; omega
  have bt : (b.take k).length = k := by simp; omega
  have h := congrArg Prod.fst (wPre_eq (m.take k) (b.take k) (2 ^ k) (mt.trans bt.symm) (by rw [mt]))
  simp only [term,tile,weight,item,loTerm,m2B_eq,Lvm.Typed.KT.m2_eq,cubeAt_ker,low_eq _ _ _ hk hm,
    low_eq _ _ _ hk hb,multiplyGatherFactors_eq,fin_m2U_eq,cross,wPreH_eq,h,diag,List.map_map]
  simp only [← List.sum_map_mul_left,← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
  have hj' := List.mem_range.mp hj
  simp only [Function.comp_apply,qv,ha.1,one_mul,eq_add m _ j k hm hk ha.2.1 hj',
    eq_add b _ j k hb hk ha.2.2 hj']
  ring


theorem run_eq (r : SRunF) (hr : useRun r = true) (m b : List FE2) (fa : Nat → FE2)
    (hm : 11 ≤ m.length) (hb : 11 ≤ b.length) :
    (((base r).map (item r.n)).map (term m b fa)).sum =
      (r.ents.map (qv fa (eqAtF m) (eqAtF b))).sum := by
  simp only [useRun,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hr
  obtain ⟨⟨hp,hR,_,hk⟩,h⟩ := hr
  have he : r.ents = (base r).flatMap (diag r.n) := by
    simp only [SRunF.ents,SRun.ents,base,List.flatMap_assoc,List.flatMap_map,
      diag,SRunF.toSRun,hp,hR,pow_zero,one_mul]
  rw [he,sum_map_flatMapF,List.map_map]
  exact congrArg List.sum (List.map_congr_left fun a ha =>
    term_eq m b fa hm hb r.n (by omega) a (h a ha))

def splitRuns : List SRunF → List SRunF × List Item
  | [] => ([],[])
  | r :: rs =>
    let t := splitRuns rs
    if useRun r then (t.1,(base r).map (item r.n) ++ t.2)
    else (r::t.1,t.2)

private theorem split_ok (rs : List SRunF) (ok : rs.all SRunF.okB = true) :
    (splitRuns rs).1.all SRunF.okB = true := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    simp only [splitRuns]
    split <;> simp only [List.all_cons,ok.1,ih ok.2,Bool.and_self]

private theorem split_sum (rs : List SRunF) (m b : List FE2) (fa : Nat → FE2)
    (hm : 11 ≤ m.length) (hb : 11 ≤ b.length) :
    ((rs.flatMap SRunF.ents).map (qv fa (eqAtF m) (eqAtF b))).sum =
      (((splitRuns rs).1.flatMap SRunF.ents).map (qv fa (eqAtF m) (eqAtF b))).sum +
      ((splitRuns rs).2.map (term m b fa)).sum := by
  induction rs with
  | nil => simp [splitRuns]
  | cons r rs ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih]
    simp only [splitRuns]
    split
    · rename_i h
      rw [List.map_append,List.sum_append,run_eq r h m b fa hm hb]
      ac_rfl
    · simp only [List.flatMap_cons,List.map_append,List.sum_append,add_assoc]

abbrev Rows := Array (Key × Array Low)

def plan (p : PT) : PT × Rows :=
  let t := splitRuns p.str.toList
  ({p with str := t.1.toArray}, ((packed t.2).map fun z => (z.1,z.2.toArray)).toArray)

theorem plan_ok (P : PT) (h : P.okB = true) : (plan P).1.okB = true := by
  simp only [plan,PT.okB,PT.kok,Bool.and_eq_true,List.toList_toArray] at h ⊢
  exact ⟨h.1,⟨⟨⟨h.2.1.1.1,split_ok _ h.2.1.1.2⟩,h.2.1.2⟩,h.2.2⟩⟩

def row (m b : List FE2) (fa : Nat → FE2) (mh bh : Array FE2) (ts : Array Tab) (z : Key × Array Low) : FE2 :=
  let t := select m b ts z.1.1
  m2B (weight m b fa mh bh t z.1) (sumArrU z.2 (loTerm t))

def evaluate (rs : Rows) (m b : List FE2) (fa : Nat → FE2) (mh bh : Array FE2) (ts : Array Tab) : FE2 :=
  (rs.toList.map (row m b fa mh bh ts)).sum

theorem row_eq (m b : List FE2) (fa : Nat → FE2) (z : Block) :
    row m b fa (kerF (m.drop 11)) (kerF (b.drop 11)) (tables m b) (z.1,z.2.toArray) =
      ((expand z).map (term m b fa)).sum := by
  simp only [row,select_eq,m2B_eq,Lvm.Typed.KT.m2_eq,sumArrU_eq,expand,List.map_map,
    ← List.sum_map_mul_left]
  rfl

theorem evaluate_eq (P : PT) (m b : List FE2) (fa : Nat → FE2) (hm : 11 ≤ m.length) (hb : 11 ≤ b.length) :
    ((plan P).1.ents.map (qv fa (eqAtF m) (eqAtF b))).sum +
    evaluate (plan P).2 m b fa (kerF (m.drop 11)) (kerF (b.drop 11)) (tables m b) =
    (P.ents.map (qv fa (eqAtF m) (eqAtF b))).sum := by
  simp only [plan,PT.ents,PT.kents,List.toList_toArray,List.map_append,List.sum_append,evaluate,List.map_map,
    Function.comp_def,row_eq]
  rw [← sum_map_flatMapF,packed_eq,split_sum P.str.toList m b fa hm hb]
  ac_rfl

theorem reorder (a b c d e f : FE2) : a+b+c+d+e+f = a+f+b+c+d+e := by ac_rfl


private def prep (t : Array FE2 × Nat) :=
  if t.1.size = 0 then #[] else prepareGather t.1.size fun i => t.1.getD i 0

/-- Reuse prepared row factors and the column kernels in the shared
paired tables. The fallback handles any absent segment. -/
def fromTabs (m b : List FE2) (ts : PTTabs) : Array Tab :=
  Array.ofFn fun i : Fin 4 =>
    let k := i.val+1
    let x := ts.smP.getD k #[]
    let y := prep (ts.sb.getD k (#[],0))
    ⟨if x.size = 0 then lowTable m k else x,
      if y.size = 0 then lowTable b k else y,cross m b k⟩

private theorem prep_at (a : Array (Array FE2 × Nat)) (k : Nat) :
    (a.map prep).getD k #[] = prep (a.getD k (#[],0)) := by
  by_cases hk : k < a.size
  · simp [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem hk]
  · simp [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_none (Nat.le_of_not_lt hk),prep]

private theorem table_at (p : List FE2) (hp : 11 ≤ p.length) (ks : List Nat) (k : Nat) (hk : k ≤ 11) :
    let a := kTabG (fun j => (sfSeg p j).length) (gSf p (kerF (p.take 11)) (kerF (p.drop 11))) ks
    let v := prep (a.getD k (#[],0))
    (if v.size = 0 then lowTable p k else v) = lowTable p k := by
  dsimp only [kTabG]
  rw [getD_mapRange _ _ _ k (by omega)]
  split
  · rw [gSf_eq p _ _ rfl rfl, sfSeg,ite_eq_left hk]
    have hl : ((p.drop k).take (11-k)).length = 11-k := by simp; omega
    unfold prep
    simp only [kerF_size,hl,show 2^(11-k) ≠ 0 by positivity,↓reduceIte,lowTable]
    split <;> rfl
  · simp [prep]

theorem fromTabs_eq (ks : PTKs) (m b : List FE2) (hm : 11 ≤ m.length) (hb : 11 ≤ b.length) :
    fromTabs m b (mkPTTabs ks m b (mkSEqF m).lo (mkSEqF b.tail).lo (mkSEqF b).lo
      (mkSEqF m).hi (mkSEqF b).hi) = tables m b := by
  unfold fromTabs tables
  congr 1
  funext i
  have h : i.val+1 ≤ 11 := by omega
  dsimp only [mkPTTabs,mkSEqF]
  rw [← show prep = (fun t => if t.1.size = 0 then #[] else prepareGather t.1.size fun i => t.1.getD i 0) from rfl]
  rw [prep_at,table_at m hm ks.sm _ h,table_at b hb ks.sb _ h]
  rfl

end Lvm6.V.Diagonal

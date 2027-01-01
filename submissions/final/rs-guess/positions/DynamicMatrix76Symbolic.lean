import DynamicMatrix76Rows

namespace Trial.Entry.DynamicMatrix.Symbolic
open Lvm Lvm.E2V Lvm.Typed Lvm.Loop.Build Lvm6 Lvm6.V
open LeanVM.Parameters LeanVM.Protocol.Whir
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

abbrev Address := Nat × Option Nat
abbrev Key := Address × List Nat
abbrev Term := Key × FE2
abbrev Form := List Term

def resolve (v : Values) (a : Address) : Nat :=
  a.1 + (a.2.map fun i => 1048576 + v.offsets.getD i 0).getD 0

noncomputable def factor (v : Values) (xs : List Nat) : K :=
  (xs.map fun i => FK.toBF64 (v.coeff.getD i 0)).prod

noncomputable def lower (v : Values) (f : Form) : Sparse.Form :=
  f.map fun t => (resolve v t.1.1,t.2.toE2 * algebraMap K E2 (factor v t.1.2))

noncomputable def value (v : Values) (z : Sparse.Memory) (t : Term) : E2 :=
  t.2.toE2 * algebraMap K E2 (factor v t.1.2) * algebraMap K E2 (z (resolve v t.1.1))

noncomputable def total (v : Values) (z : Sparse.Memory) (f : Form) : E2 :=
  (f.map (value v z)).sum

theorem lower_eval (v : Values) (z : Sparse.Memory) (f : Form) :
    Sparse.eval (lower v f) z = total v z f := by
  simp [Sparse.eval,lower,total,List.map_map,Function.comp_def]
  rfl

-- Sorting is an efficiency choice. Soundness requires only a permutation,
-- since merge checks the full key before adding any two coefficients.
def tag (k : Key) := ((k.1.1 * 1757 + k.1.2.getD 1756) * 11138 + k.2.headD 11137)
def le (a b : Term) := decide (tag a.1 ≤ tag b.1)
def push (t : Term) (f : Form) :=
  if t.2 = 0 then f else
  match f with
  | [] => [t]
  | h :: l =>
    if t.1 = h.1 then
      if t.2 + h.2 = 0 then l else (h.1,t.2 + h.2) :: l
    else t :: f

def check (p m : Form) : Bool :=
  decide (p = m) || (((p ++ m).mergeSort le).foldr push []).isEmpty

theorem push_ok (v : Values) (z : Sparse.Memory) (t : Term) (f : Form) :
    total v z (push t f) = value v z t + total v z f := by
  unfold push
  split
  · rename_i h
    simp [value,h]
  · cases f with
    | nil => simp [total]
    | cons h l =>
      simp only
      split
      · rename_i eq
        have add : value v z (h.1,t.2 + h.2) = value v z t + value v z h := by
          simp [value,eq,FE2.toE2_add,add_mul]
        split
        · rename_i zero
          have e : value v z t + value v z h = 0 := by rw [← add,zero]; simp [value]
          simp [total,← add_assoc,e]
        · simp [total,add,add_assoc]
      · simp [total]

theorem check_ok (v : Values) (z : Sparse.Memory) (p m : Form) (h : check p m = true) :
    Sparse.eval (lower v p) z = Sparse.eval (lower v m) z := by
  rw [check,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with rfl | h
  · rfl
  have fold (l : Form) : total v z (l.foldr push []) = total v z l := by
    induction l with
    | nil => rfl
    | cons t l ih => rw [List.foldr_cons,push_ok,ih]; simp [total]
  have sorted : total v z ((p++m).mergeSort le) = total v z (p++m) :=
    ((List.mergeSort_perm (p++m) le).map (value v z)).sum_eq
  have zero := fold ((p++m).mergeSort le)
  rw [List.isEmpty_iff.mp h,sorted] at zero
  have e : 0 = total v z p + total v z m := by simpa [total] using zero
  rw [lower_eval,lower_eval]
  calc
    _ = total v z p + (total v z m + total v z m) := by rw [CharTwo.add_self_eq_zero,add_zero]
    _ = _ := by rw [← add_assoc,← e,zero_add]

-- Route moves start in the public region. Every inverse fixes every one of
-- these columns, irrespective of how many openings share the same position.
abbrev Step := Key × FK
abbrev Plan := Nat → List Step
abbrev Rows := Nat → Fin 4 → Form

def image (s : Plan) (a : Address) : List Step :=
  if a.2.isSome || decide (1048576 ≤ a.1) then [((a,[]),1)] else s a.1

def scale (c : FE2) (x : FK) := if x = 1 then c else FE2.mulK c x

theorem scale_eq (c : FE2) (x : FK) : scale c x = c * FE2.ofK x := by
  by_cases h : x = 1
  · rw [h,scale,ite_eq_left rfl,show FE2.ofK 1 = 1 from rfl,mul_one]
  · rw [scale,ite_eq_right h,fe2MulK_eq]

def substTerm (t : Term) (u : Step) : Term :=
  ((u.1.1,t.1.2 ++ u.1.2),scale t.2 u.2)

def expand (s : Plan) (f : Form) :=
  f.flatMap fun t => (image s t.1.1).map (substTerm t)

def pass (s : Plan) (r : Rows) : Rows := fun i k => expand s (r i k)

noncomputable def readStep (v : Values) (t : Step) : Nat × K :=
  (resolve v t.1.1,t.2.toBF64 * factor v t.1.2)

noncomputable def inv (v : Values) (s : Plan) : Sparse.Inverse :=
  fun i => (image s (i,none)).map (readStep v)

noncomputable def rows (v : Values) (r : Rows) : Sparse.Rows :=
  fun i k => lower v (r i k)

theorem inv_ok (v : Values) (s : Plan) (a : Address) :
    inv v s (resolve v a) = (image s a).map (readStep v) := by
  obtain ⟨y,_|j⟩ := a
  · simp [resolve,inv]
  · have hi : 1048576 ≤ resolve v (y,some j) := by simp [resolve]; omega
    simp only [inv,image,hi,decide_true,Bool.or_true,Option.isSome_some,Bool.true_or,ite_true]
    simp [readStep,resolve]

theorem expand_ok (v : Values) (s : Plan) (f : Form) :
    lower v (expand s f) = Sparse.expand (inv v s) (lower v f) := by
  induction f with
  | nil => simp [lower,expand,Sparse.expand]
  | cons t l ih =>
    simp only [lower,expand,Sparse.expand,List.flatMap_cons,List.map_append,List.map_cons,
      inv_ok,List.map_map,Function.comp_def] at ih ⊢
    rw [ih]
    apply congrArg (· ++ _)
    apply List.map_congr_left
    intro u _
    simp [substTerm,scale_eq,readStep,factor,map_mul]
    ac_rfl

theorem pass_ok (v : Values) (s : Plan) (r : Rows) :
    rows v (pass s r) = Sparse.pass (inv v s) (rows v r) := by
  funext i k
  exact expand_ok _ _ _

def verify (p m : Rows) (i : Nat) :=
  check (p i 0) (m i 0) && check (p i 1) (m i 1) &&
  check (p i 2 ++ p i 3) (m i 2 ++ m i 3)

theorem verify_ok (v : Values) (p m : Rows) (a b c : Plan)
    (ok : ∀ i, verify p (pass c (pass b (pass a m))) i = true) :
    Sparse.Matches (rows v p)
      (Sparse.pass (inv v c) (Sparse.pass (inv v b) (Sparse.pass (inv v a) (rows v m)))) := by
  rw [← pass_ok,← pass_ok,← pass_ok]
  intro i w
  have h := ok i
  simp only [verify,Bool.and_eq_true] at h
  refine ⟨check_ok v w _ _ h.1.1,check_ok v w _ _ h.1.2,?_⟩
  simpa only [rows,lower,List.map_append] using check_ok v w _ _ h.2


def bounded (n : Nat) (r : Rows) : Rows :=
  fun i k => if i < n then r i k else []

-- Stream each symbolic term through all three plans before visiting the
-- next one. Intermediate images need no temporary lists of terms.
@[inline] def through {α : Type} (s : Plan) (next : α → Term → α)
    (acc : α) (t : Term) : α :=
  (image s t.1.1).foldl (fun u x => next u (substTerm t x)) acc

theorem through_eq {α : Type} (s : Plan) (next : α → Term → α)
    (f : Form) (acc : α) :
    f.foldl (through s next) acc = (expand s f).foldl next acc := by
  induction f generalizing acc with
  | nil => rfl
  | cons t ts ih =>
    rw [List.foldl_cons,ih]
    simp only [expand,List.flatMap_cons,List.foldl_append,List.foldl_map,through]

def fused (a b c : Plan) (m : Rows) : Rows := fun i k =>
  ((m i k).foldl (through a (through b (through c (fun (ts : Form) t => t :: ts)))) []).reverse

theorem fused_eq (a b c : Plan) (m : Rows) :
    fused a b c m = pass c (pass b (pass a m)) := by
  funext i k
  rw [fused,through_eq,through_eq,through_eq]
  have rev (ts acc : Form) : ts.foldl (fun l t => t :: l) acc = ts.reverse ++ acc := by
    induction ts generalizing acc with
    | nil => rfl
    | cons t ts ih => simp only [List.foldl_cons,ih,List.reverse_cons,List.append_assoc,List.singleton_append]
  rw [rev,List.append_nil,List.reverse_reverse]
  rfl

def checkFinite (n : Nat) (p m : Rows) (a b c : Plan) : Bool :=
  (List.range n).all (verify p (fused a b c m))

theorem finite_ok (v : Values) (n : Nat) (p m : Rows) (a b c : Plan)
    (ok : checkFinite n p m a b c = true) :
    Sparse.Matches (rows v (bounded n p))
      (Sparse.pass (inv v c) (Sparse.pass (inv v b)
        (Sparse.pass (inv v a) (rows v (bounded n m))))) := by
  rw [checkFinite,fused_eq] at ok
  apply verify_ok
  intro i
  by_cases h : i < n
  · have eq := List.all_eq_true.mp ok i (List.mem_range.mpr h)
    simpa only [bounded,verify,pass,h,ite_true] using eq
  · simp [verify,bounded,pass,h,expand,check]

end Trial.Entry.DynamicMatrix.Symbolic

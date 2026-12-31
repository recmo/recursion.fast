import GuardWf76
namespace Trial.Entry.DynamicMatrix.Child.Shape
open RecursionFast LeanVM.Parameters Lvm Lvm.Typed Lvm.Loop Lvm.Loop.Build
open Lvm6 Lvm6.Gsp Lvm6.Ty Lvm6.Node.Dep
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

deriving instance DecidableEq for Coeff

def simple (r : Tag) :=
  match (read blank r).op with
  | .e2 _ _ => false
  | _ => true

def paired : Tag → Tag → Bool
  | .fixed r, .fixed q => twinsTplH [r,q]
  | .linear xs c false, .linear ys d true => decide (c = d) && (ys == xs)
  | _,_ => false

def pairCheck : List Tag → Bool
  | [] => true
  | [r] => simple r
  | r::q::rs => if simple r then pairCheck (q::rs) else paired r q && pairCheck rs

theorem single_ok (s : Pins) (r : Tag) (h : simple r = true) (rs : List Row)
    (ok : twinsTplH rs = true) : twinsTplH (read s r :: rs) = true := by
  cases r with
  | fixed x =>
    obtain ⟨op,ty,args⟩ := x
    cases rs <;> cases op <;> first | exact ok | contradiction
  | digest => cases rs <;> exact ok
  | route => cases rs <;> exact ok
  | linear => contradiction

theorem double_ok (s : Pins) (r q : Tag) (h : simple r = false) (z : paired r q = true)
    (rs : List Row) (ok : twinsTplH rs = true) :
    twinsTplH (read s r :: read s q :: rs) = true := by
  cases r with
  | fixed x =>
    cases q with
    | fixed y =>
      obtain ⟨op,ty,args⟩ := x
      cases op <;> try contradiction
      rename_i f hi
      cases hi
      · simp only [paired,twinsTplH,Bool.and_eq_true] at z
        simp only [read,twinsTplH,Bool.and_eq_true,ok,and_true]
        exact z.1
      · contradiction
    | _ => contradiction

  | digest => contradiction
  | route => contradiction
  | linear xs c hi =>
    cases hi
    · cases q with
      | linear ys d hi =>
        cases hi
        · contradiction
        · simp only [paired,Bool.and_eq_true,decide_eq_true_eq] at z
          obtain ⟨rfl,z⟩ := z
          simp [read,twinsTplH,ok,z]
      | _ => contradiction
    · contradiction

theorem pairCheck_ok (s : Pins) : ∀ xs, pairCheck xs = true →
    twinsTplH (xs.map (read s)) = true
  | [],_ => rfl
  | [r],ok => single_ok s r ok [] rfl
  | r :: q :: rs,ok => by
    rw [pairCheck] at ok
    split at ok
    · rename_i h
      exact single_ok s r h _ (pairCheck_ok s (q::rs) ok)
    · rename_i h
      rw [Bool.and_eq_true] at ok
      exact double_ok s r q (Bool.eq_false_iff.mpr h) ok.1 _ (pairCheck_ok s rs ok.2)

theorem twins_ok (s : Pins) (k e : Nat) (bs : List Batch)
    (ok : (bs.all fun b => pairCheck b.2) = true) :
    twinsOkBH (program s k e bs) = true := by
  simp only [twinsOkBH,program,List.all_map,List.all_eq_true,Function.comp_def]
  intro b hb
  exact pairCheck_ok s _ (List.all_eq_true.mp ok b hb)

end Trial.Entry.DynamicMatrix.Child.Shape

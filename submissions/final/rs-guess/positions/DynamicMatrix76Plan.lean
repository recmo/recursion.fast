import DynamicMatrix76Symbolic

namespace Trial.Entry.DynamicMatrix.Symbolic
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters Packed674.Shared
set_option autoImplicit false
set_option maxHeartbeats 140000
set_option maxRecDepth 8192

def fixed (e : EntT) : Term := (((e.y,none),[]),e.c)
def plain (p : Patch) : Bool :=
  if p.field = 0 then decide (1048576 ≤ p.base.y)
  else if p.field = 1 then p.base.c.im == 0 else p.base.c.re == 0
def atom (p : Patch) : Term :=
  if p.field = 0 then (((p.base.y-1048576,some p.idx),[]),p.base.c)
  else (((p.base.y,none),[p.idx]),if p.field = 1 then 1 else ⟨0,1⟩)

noncomputable def den (v : Values) (t : Term) :=
  (resolve v t.1.1,t.2.toE2 * algebraMap K E2 (factor v t.1.2))

theorem fixed_den (v : Values) (e : EntT) : den v (fixed e) = (e.y,cE e) := by
  simp [den,fixed,resolve,factor,cE]

theorem patch_den (v : Values) (p : Patch) (ok : validPatch p = true) (hp : plain p = true) :
    let e := unpackEntry (patchWord v p)
    e.x = p.base.x ∧ e.o = p.base.o ∧ den v (atom p) = (e.y,cE e) := by
  rcases p with ⟨⟨o,x,y,⟨a,b⟩⟩,field,i⟩
  simp only [validPatch,Bool.and_eq_true,decide_eq_true_eq] at ok
  have ho : o < 4 := by omega
  have hx : x < 1048576 := by omega
  by_cases h : field = 0
  · have hy : 1048576 ≤ y := by simpa [plain,h] using hp
    have e : patchWord v ⟨⟨o,x,y,⟨a,b⟩⟩,field,i⟩ =
        packEntry ⟨o,x,y+v.offsets.getD i 0,⟨a,b⟩⟩ := by
      simp only [patchWord,packEntry,h,ite_true,Nat.shiftLeft_eq]
      congr 1; omega
    rw [e,roundtrip _ ho hx]
    simp [atom,h,den,factor,cE,resolve]
    omega
  by_cases h1 : field = 1
  · have hb : b = 0 := by simpa [plain,h,h1] using hp
    subst b
    have e : patchWord v ⟨⟨o,x,y,⟨a,0⟩⟩,field,i⟩ =
        packEntry ⟨o,x,y,FE2.ofK (v.coeff.getD i 0)⟩ := by simp [patchWord,h1,packEntry,FE2.ofK]
    rw [e,roundtrip _ ho hx]
    simp [atom,h1,den,factor,cE,resolve]
    rfl
  · have ha : a = 0 := by simpa [plain,h,h1] using hp
    subst a
    have e : patchWord v ⟨⟨o,x,y,⟨0,b⟩⟩,field,i⟩ =
        packEntry ⟨o,x,y,⟨0,v.coeff.getD i 0⟩⟩ := by simp [patchWord,h,h1,packEntry]
    rw [e,roundtrip _ ho hx]
    have eq : (⟨0,v.coeff.getD i 0⟩ : FE2) = ⟨0,1⟩ * FE2.ofK (v.coeff.getD i 0) := by
      rw [mul_comm,show (⟨0,1⟩ : FE2) = xPowT 1 from rfl,ofK_mul_xPowT]
      rfl
    simp [atom,h,h1,den,factor,cE,resolve]
    rw [Array.getD_eq_getD_getElem?] at eq
    rw [eq]
    simp
    exact Or.inl rfl

def select {α : Type} (es : List α) (base : α → EntT) (term : α → Term) (i : Nat) (k : Fin 4) :=
  (es.filter fun e => decide (inOE k.val (base e).o ∧ (base e).x = i)).map term

theorem select_ok {α : Type} (v : Values) (es : List α) (base : α → EntT)
    (term : α → Term) (f : α → EntT) (i : Nat) (k : Fin 4)
    (ok : ∀ e ∈ es, (f e).x = (base e).x ∧ (f e).o = (base e).o ∧ den v (term e) = ((f e).y,cE (f e))) :
    lower v (select es base term i k) = formRows (es.map f) i k := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨hx,ho,eq⟩ := ok e List.mem_cons_self
    specialize ih fun u hu => ok u (List.mem_cons_of_mem _ hu)
    simp only [select,List.filter_cons,List.map_cons,formRows,hx,ho,lower,den] at *
    split <;> simp only [List.map_cons,eq,ih]

def packed (t : Template) : Rows := fun i k =>
  select (constantRows t) visible (fixed ∘ visible) i k ++ select t.patches.toList Patch.base atom i k

theorem packed_ok (t : Template) (ok : valid t = true)
    (hp : t.patches.toList.all plain = true) (a b : Array Nat) :
    rows (values a b) (packed t) = formRows (sourceRows t a b) := by
  funext i k
  simp only [valid,Bool.and_eq_true] at ok
  have h := ok.2
  have c := select_ok (values a b) (constantRows t) visible (fixed ∘ visible) visible i k
    (fun e _ => ⟨rfl,rfl,fixed_den _ _⟩)
  have p := select_ok (values a b) t.patches.toList Patch.base atom
    (fun p => unpackEntry (patchWord (values a b) p)) i k
    (fun e he => patch_den _ _ (List.all_eq_true.mp h e he) (List.all_eq_true.mp hp e he))
  simp only [rows,packed,lower,List.map_append,formRows,sourceRows,List.filter_append] at c p ⊢
  rw [c,p]

end Trial.Entry.DynamicMatrix.Symbolic

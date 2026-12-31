import DynamicMatrix76Routes

namespace Trial.Entry.DynamicMatrix.Child.Shape
open Packed674.Unified Packed674.Unified.Terminal Lvm Lvm.Typed Lvm6 Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Asm Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Leaf.Dep
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.QSig Lvm.Bits Lvm.BitsTab
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxRecDepth 8192

def foldT (c : Coeff) (z : C2) : Nat → List RndC → List C2 → Asm C2
  | 0, _, ls => pure (ls.headD z)
  | j+1, rc, ls => do
    let r := rc.headD (zR z)
    let w ← linear c r.α r.β
    let next ← lift (mapB (fun i =>
      let l := ls.getD (2*i) z
      let h := ls.getD (2*i+1) z
      if l == z then pure h else g2Mul w l h) (List.range (2^j)))
    foldT c z j rc.tail next

theorem fold_ok (s : Pins) (c : Coeff) (z : C2) (n : Nat) (rc : List RndC) (ls : List C2) :
    run s (foldT c z n rc ls) = Trial.fold (some (s.word c)) z z n rc ls := by
  induction n generalizing rc ls with
  | zero => rfl
  | succ n ih => simp only [foldT,Trial.fold,run_bind,run_linear,run_lift,ih]

theorem map_eq {α : Type} {n : Nat} {f g : Nat → BM α} (h : ∀ i < n,f i = g i) :
    mapB f (List.range n) = mapB g (List.range n) := by
  suffices ∀ xs : List Nat,(∀ i ∈ xs,f i = g i) → mapB f xs = mapB g xs from
    this _ (fun i hi => h i (List.mem_range.mp hi))
  intro xs
  induction xs with
  | nil => exact fun _ => rfl
  | cons i is ih =>
    intro he
    simp only [mapB,he i List.mem_cons_self,ih (fun u hu => he u (List.mem_cons_of_mem _ hu))]

def valuesT (rc : List RndC) (rows : List (List (Option Nat))) (g : Cell) :
    Asm (List C2 × List (List C2)) := do
  let z ← lift (g2Zero ⟨g,g⟩)
  let vs ← mapT (fun i => do
    let v ← foldT (.first ⟨i%31,by omega⟩) z 7 rc (lanes z (rows.getD i []))
    lift (g2Add v (ld2 (pbC+200+2*i)))) (List.range 31)
  pure (vs,[])

def finalsT (n : Nat) (rc : List RndC) (rows : List (List (Option Nat))) (g : Cell) :
    Asm (List C2) := do
  let z ← lift (g2Zero ⟨g,g⟩)
  mapT (fun i => foldT (.second ⟨i%20,by omega⟩) z n rc
    (lanesC false z.re n (rows.getD i []))) (List.range 20)

theorem values_ok (a b : Array Nat) (rc : List RndC) (hi : List C2) (ps : List Cell)
    (rows : List (List (Option Nat))) (g : Cell) :
    run (pins a b) (valuesT rc rows g) = publicVals (positions Auth.first a) rc hi ps rows g := by
  have len : (positions Auth.first a).size = 31 := by simp [positions,Auth.first]
  simp only [valuesT,publicVals,run_bind,run_lift,run_mapT,run_pure,fold_ok,len]
  refine bindEq rfl fun z => bindEq ?_ fun _ => rfl
  apply map_eq
  intro i hi
  simp only [pins,Coeff.read,Nat.mod_eq_of_lt hi]

theorem finals_ok (a b : Array Nat) (n : Nat) (rc : List RndC)
    (rows : List (List (Option Nat))) (g : Cell) :
    run (pins a b) (finalsT n rc rows g) = (do
      let z ← g2Zero ⟨g,g⟩
      mapB (fun i => Trial.fold (some (kOf (positions Auth.second b)[i]!)) z z n rc
        (lanesC false z.re n (rows.getD i []))) (List.range (positions Auth.second b).size)) := by
  have len : (positions Auth.second b).size = 20 := by simp [positions,Auth.second]
  simp only [finalsT,run_bind,run_lift,run_mapT,fold_ok,len]
  refine bindEq rfl fun z => ?_
  apply map_eq
  intro i hi
  simp only [pins,Coeff.read,Nat.mod_eq_of_lt hi]

end Trial.Entry.DynamicMatrix.Child.Shape

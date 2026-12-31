import DynamicMatrix76Products
import DynamicMatrix76Folds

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

def glueT (wGp : List RndC → List C2 → Cell → BM C2) (rcP : List RndC) (oc : TailOut2C)
    (rc : List RndC) (τ : List C2) (gate : Cell) : Asm C2 := do
  let y := rc.map (·.α) ++ τ
  let pv ← lift (wGp rcP y gate)
  let z ← lift (g2Zero oc.lam)
  let one ← lift (g2Const 1 z)
  let ev ← lift (prodFG z one (eqFac z one oc.z) oc.z.length y)
  let acc1 ← lift (g2Mul oc.lam ev pv)
  let lam2 ← lift (g2Mul oc.lam oc.lam z)
  let ev' ← lift (prodFG z one (eqFac z one oc.z') oc.z'.length y)
  let acc2 ← lift (g2Mul lam2 ev' acc1)
  colsT z one oc.lam y lam2 acc2

theorem glue_ok (a b : Array Nat) (w : List RndC → List C2 → Cell → BM C2)
    (rs : List RndC) (oc : TailOut2C) (ws : List (List C2)) (rc : List RndC)
    (τ : List C2) (gate : Cell) :
    run (pins a b) (glueT w rs oc rc τ gate) =
      Trial.glue (positions Auth.first a) w rs oc ws rc τ gate := by
  simp only [glueT,Trial.glue,run_bind,run_lift,cols_ok]

def middleT (ℓ ko aRnd aHi aOod aY aLam : Nat) (o : Open4Q) (eOpen wdI : Nat) (gate : Cell) :
    Asm (List RndC × TailOut2C × List (List C2)) :=
  lift (roundsGen 16 ℓ aRnd gate) >>= fun rc =>
  pure ([] : List Cell) >>= fun ps =>
  valuesT rc (canonOpenRows4 o wdI (eOpen+1)) gate >>= fun r =>
  pure (rc, ⟨(List.range ℓ).map fun j => ld2 (aHi+2*j),
    (List.range (ko+1)).map fun j => ld2 (aOod+9*j),
    (List.range (ko+1)).map fun j => ld2 (aOod+9*(ko+1+j)),
    ld2 aY,ld2 (aY+2),ps,ansAt aLam 0,r.1⟩,r.2)

theorem middle_ok (a b : Array Nat) (kq ℓ ko t aRnd aHi aOod aY aPos aLam : Nat)
    (o : Open4Q) (eOpen wdI : Nat) (gate : Cell) :
    run (pins a b) (middleT ℓ ko aRnd aHi aOod aY aLam o eOpen wdI gate) =
      levelGenW4_2 (kq := kq) ℓ ko t (fun _ _ => pure [])
        (publicVals (positions Auth.first a)) aRnd aHi aOod aY aPos aLam o eOpen wdI gate := by
  simp only [middleT,levelGenW4_2,run_bind,run_lift,run_pure]
  refine bindEq rfl fun rc => bindEq rfl fun ps => bindEq (values_ok a b rc _ ps _ _) fun _ => rfl

def finalT (nf κ ℓ : Nat) (wG : List RndC → List C2 → Cell → Asm C2)
    (aRnd aSc aSum : Nat) (o : Open4Q) (eOpen wdI : Nat) (σc : C2) (gate : Cell) : Asm FinOutC :=
  let rc := roundsCells ℓ aRnd
  let sc := (List.range nf).map fun j => ld2 (aSc+2*j)
  pure ([] : List Cell) >>= fun ps =>
  finalsT ℓ rc (canonOpenRows4 o wdI (eOpen+1)) gate >>= fun fs =>
  pure ((List.range 20).map fun i => ld2 (pbC+400+2*i)) >>= fun es =>
  lift (chkEqsG fs es gate) >>= fun _ =>
  lift (foldsCG σc rc) >>= fun σf =>
  lift (sc2 κ aSum σf) >>= fun sr =>
  lift (g2Zero σc) >>= fun z =>
  lift (mleG z κ sc sr.1) >>= fun mv =>
  wG rc sr.1 gate >>= fun wv =>
  lift (g2Mul wv mv sr.2) >>= fun e =>
  lift (g2Assert e gate) >>= fun _ =>
  pure ⟨rc,sc,ps,sr.1⟩

theorem final_ok (a b : Array Nat) (kq nf κ ℓ : Nat)
    (w : List RndC → List C2 → Cell → BM C2) (rs : List RndC) (oc : TailOut2C)
    (ws : List (List C2)) (aRnd aSc aPos aSum : Nat) (o : Open4Q)
    (eOpen wdI : Nat) (σc : C2) (gate : Cell) :
    run (pins a b) (finalT nf κ ℓ (glueT w rs oc) aRnd aSc aSum o eOpen wdI σc gate) =
      finGen4 (kq := kq) nf κ ℓ (fun _ _ => pure [])
        (fun rc _ rows g => do
          let zz ← g2Zero ⟨g,g⟩
          mapB (fun i => Trial.fold (some (kOf (positions Auth.second b)[i]!)) zz zz ℓ rc
            (lanesC false zz.re ℓ (rows.getD i []))) (List.range (positions Auth.second b).size))
        (fun _ _ _ => pure ((List.range (positions Auth.second b).size).map fun i => ld2 (pbC+400+2*i)))
        (Trial.glue (positions Auth.first a) w rs oc ws)
        aRnd aSc aPos aSum o eOpen wdI σc gate := by
  have len : (positions Auth.second b).size = 20 := by simp [positions,Auth.second]
  simp only [finalT,finGen4,run_bind,run_lift,run_pure,finals_ok,len,glue_ok a b w rs oc ws]

end Trial.Entry.DynamicMatrix.Child.Shape

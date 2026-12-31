import DynamicMatrix76Stages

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

def batchT (c : Config) (geo : Geo4) (plan : List PE6) (os : List Open4Q) (t : TreeOutC) (o : PureOutE) (layL layP : Lay) (gate : Cell)
    (z one : C2) (rp : RingPhC) : Asm Unit := do
  let z0All := geo.drawsIn 1 2
  let z0 := z0All.take 22
  let z0' := z0All.drop 22
  let o0 := os.getD 0 default
  let o1 := os.getD 1 default
  let i0Rnd := iopen
  let i0Hi  := i0Rnd + 21
  let i0Ood := i0Hi + 3
  let i0Y   := i0Ood + 1
  let i0Pos := i0Ood + 2
  let i0Lam := i0Pos + 1
  let i1Rnd := i0Lam + 2
  let i1Sc  := i1Rnd + 3*c.r
  let i1Pos := i1Sc + 2
  let i1Sum := i1Pos + 2
  let (r0,c0,_) ← middleT 7 14 (geo.laneAt i0Rnd) (geo.laneAt i0Hi) (geo.laneAt i0Ood)
    (geo.laneAt i0Y) (geo.laneAt i0Lam) o0 (eLane6 plan o0.i0) 97 gate
  let s1 ← lift (claimGlue2G rp.val r0 c0)
  let rS := o.sp.r
  let rhoP := o.link.shift
  let lamL := o.link.kchal.drop 12
  let rY := o.ty.ry.take 21
  let tY := o.ty.ry.getD 21 z
  let rhoXFull := rhoP.take 9 ++ [rhoP.getD 11 z]
  let rhoXLo64 := rhoP.take 6 ++ [z, z, z, rhoP.getD 11 z]
  let rhoX60_63 := rhoP.take 2 ++ [one, one, one, one, z, z, z, rhoP.getD 11 z]
  let nodeGs : List (List C2 → Cell → BM (List C2)) :=
    [wSingle (eqBitsClaimG (rS ++ o.sp.ϱm) 0 2),
     eqBitsFanG rS 5 3 4 25,
     wSingle (laneSumG lamL rhoP 25 96 5 9),
     wSingle (laneSumG lamL rhoP 25 0 5 9),
     wSingle (cM2G 21 15 5 nBlkLeaf4_t8 lamL rhoP),
     wSingle (laneSumG lamL rhoXFull 17 1536 5 11),
     wSingle (laneSumG lamL rhoXLo64 17 1536 5 11),
     wSingle (laneSumG lamL rhoX60_63 17 1536 5 11),
     wSingle (sflat2ClaimG rY tY o.isB2 (sflatBgOf layL) (sflatBgOf layP)),
     wSingle (sig2ClaimG rY tY o.isB2 (sigBgOf layL) (sigBgOf layP)),
     wSingle (reg2ClaimG rY tY o.isB2
       (regQs (regsOf4 0 false layL .com)) (regQs (regsOf4 0 true layP .com))
       (regQs (regsOf4 1 false layL .com))),
     wSingle (reg2ClaimG rY tY o.isB2
       (regQs (regsOf4 0 false layL .ks)) (regQs (regsOf4 0 true layP .ks))
       (regQs (regsOf4 1 false layL .ks)))]
  let w0 := fun (rc : List RndC) (τ : List C2) (g : Cell) => do
    let x := τ ++ rc.map (·.α)
    let top := x.getD 21 z
    let bot ← g2Add one top
    let y ← eqClaimG z0 x g
    let y' ← eqClaimG z0' x g
    let rt ← ringClaimG 22 (t.pt.take 21 ++ [one]) rp.ft rp.gt x g
    let rs ← ringClaimG 22 (((o.sp.pt ++ bitC z one 0 2).take 21) ++ [z]) rp.fs rp.gs x g
    let tree ← restrictHalf top [eqBitsEvenFanG t.ρ 3, fun u _ => do
      let e0 ← eqAtG z one (u.take 18) 0
      let eTop ← g2Mul e0 (u.getD 20 z) z
      eqTreeScaledG z eTop ((u.drop 18).take 2)] x g
    let node ← restrictHalf bot nodeGs x g
    QC.hornerG z rp.lam (placeC rt rs ([y,y'] ++ tree ++ node))
  let _ ← finalT c.nf c.low c.r (glueT w0 r0 c0) (geo.laneAt i1Rnd) (geo.laneAt i1Sc)
    (geo.laneAt i1Sum) o1 (eLane6 plan o1.i0) (2^c.r.succ) s1 gate
  pure ()

def finishT (c : Config) (geo : Geo4) (plan : List PE6) (os : List Open4Q) (t : TreeOutC) (o : PureOutE) (layL layP : Lay) (gate : Cell) : Asm Unit := do
  let (z, one, tv) ← lift (ccPreL t)
  let y0 := geo.scalarsAt 2
  let vs := y0 ++ tv ++ ((List.range 4).map fun m ↦ t.dd.getD (4 + m) z) ++
    ((List.range 4).map fun m ↦ (⟨hdrLaneC (21 + m), z.re⟩ : C2)) ++
    [o.sp.cout] ++ o.sp.v ++ o.link.vals ++
    [o.ty.rv.getD 1 z, o.ty.rv.getD 2 z, o.ty.rv.getD 0 z, o.ty.rv.getD 3 z]
  let rp ← lift (ringPhaseGen 17 t.s o.sp.s vs (geo.laneAt iring) gate)
  batchT c geo plan os t o layL layP gate z one rp

theorem batch_ok (a b : Array Nat) (c : Config) (hc : c.specialize = true)
    (geo : Geo4) (plan : List PE6) (os : List Open4Q)
    (t : TreeOutC) (o : PureOutE) (layL layP : Lay) (B : Nat) (gate : Cell)
    (z one : C2) (rp : RingPhC) :
    run (pins a b) (batchT c geo plan os t o layL layP gate z one rp) =
      Trial.batch c geo plan os (positions Auth.first a) (positions Auth.second b)
        t o layL layP B gate z one rp := by
  simp only [batchT,Trial.batch,hc,ite_true,run_bind,run_lift,run_pure]
  refine bindEq ?_ ?_
  · apply middle_ok
  · rintro ⟨r0,c0,p0⟩
    refine bindEq rfl fun s1 => bindEq ?_ fun _ => rfl
    apply final_ok

theorem finish_ok (a b : Array Nat) (c : Config) (hc : c.specialize = true)
    (geo : Geo4) (plan : List PE6) (os : List Open4Q)
    (t : TreeOutC) (o : PureOutE) (layL layP : Lay) (B : Nat) (gate : Cell) :
    run (pins a b) (finishT c geo plan os t o layL layP gate) =
      Trial.finish c geo plan os (positions Auth.first a) (positions Auth.second b)
        t o layL layP B gate := by
  simp only [finishT,Trial.finish,run_bind,run_lift]
  refine bindEq rfl ?_
  rintro ⟨z,one,tv⟩
  exact bindEq rfl fun rp => batch_ok a b c hc geo plan os t o layL layP B gate z one rp

end Trial.Entry.DynamicMatrix.Child.Shape

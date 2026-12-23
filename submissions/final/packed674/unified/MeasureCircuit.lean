import UnifiedDirect
import UnifiedEmit
import PackedBundle0252Part1

namespace Packed674.Unified.Cost
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.Typed Lvm.QSig Lvm.Bits Lvm.BitsTab
open Lvm hiding dot gpow
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Leaf.Dep
set_option autoImplicit false

def layout : Layout6 := { lay6Leaf4 with aQ := 11 }
def geo := mkGeo4 shape.levels Emit.plan schedule
def itree := shape.commitPart2.length
def isp := itree + shape.treePart.length
def ity := isp + (spongePartD8 12).length

def valAtJoint (z one : C2) (k : List C2 × List C2) (κ : ℕ) (rc : List RndC)
    (hi : List C2) (pc : Cell) (r : List (Option ℕ)) : BM (C2 × List C2) :=
  vChain z k.1 (max (κ + 1) 8 - 1) 0 ⟨pc, z.re⟩ >>= fun ws ↦
  mapB (fun i ↦ nStep z (k.2.getD i z) (ws.getD i z)) (List.range (max (κ + 1) 8)) >>= fun nws ↦
  mapB (novG z one nws) (List.range 8) >>= fun novs ↦
  g2Dot z ((List.range 8).map fun s ↦ (hi.getD s z, novs.getD s z)) >>= fun d ↦
  g2Mul (nws.getD κ z) d z >>= fun hv ↦
  foldG98 z ⟨pc, z.re⟩ rc ((List.range 98).map (laneCN 194 z.re r)) >>= fun lo ↦
  foldGTree96 z ⟨pc, z.re⟩ rc ((List.range 96).map (laneCN 96 z.re r)) >>= fun upper ↦
  g2Mul ((rc.drop 7).headD (zR z)).β ⟨pc, z.re⟩ ((rc.drop 7).headD (zR z)).α >>= fun c ↦
  g2Mul c lo upper >>= fun fv ↦
  g2Add fv hv >>= fun o ↦ pure (o, nws)

def valsGenJoint (_h κ : ℕ) (rc : List RndC) (hi : List C2) (ps : List Cell)
    (rows : List (List (Option ℕ))) (gate : Cell) : BM (List C2 × List (List C2)) :=
  valsPre κ 8 gate >>= fun e ↦
    mapB (fun k ↦ valAtJoint e.1 e.2.1 e.2.2 κ rc hi (ps.getD k gate) (rows.getD k []))
      (List.range ps.length) >>= fun prs ↦ pure (prs.map Prod.fst, prs.map Prod.snd)


def iring := ity + typedPart2.length
def iopen := iring + (shape.ringPart true).length

def restrictHalf (selector : C2) (gs : List (List C2 → Cell → BM (List C2)))
    (x : List C2) (g : Cell) : BM (List C2) := do
  let z ← g2Zero selector
  let ws ← mapB (fun gen => gen (x.take 21) g) gs
  mapB (fun w => g2Mul w selector z) ws.flatten

/-- Cost prototype. The public, accumulator and signature addresses still
    need the terminal layout. Cell indices do not affect these gate counts. -/
def opening (t : TreeOutC) (o : PureOutE) (layL layP : Lay) (B : ℕ) (gate : Cell) : BM Unit := do
  let (z, one, tv) ← ccPreL t
  let z0All := geo.drawsIn 1 2
  let z0 := z0All.take 22
  let z0' := z0All.drop 22
  let y0 := geo.scalarsAt 2
  let vs := y0 ++ tv ++ ((List.range 4).map fun m ↦ t.dd.getD (4 + m) z) ++
    ((List.range 4).map fun m ↦ (⟨hdrLaneC (21 + m), z.re⟩ : C2)) ++
    [o.sp.cout] ++ o.sp.v ++ o.link.vals ++
    [o.ty.rv.getD 1 z, o.ty.rv.getD 2 z, o.ty.rv.getD 0 z, o.ty.rv.getD 3 z]
  let rp ← ringPhaseGen 17 t.s o.sp.s vs (geo.laneAt iring) gate
  let o0 := Emit.openings.getD 0 default
  let o1 := Emit.openings.getD 1 default
  let i0Rnd := iopen
  let i0Hi  := i0Rnd + 24
  let i0Ood := i0Hi + 3
  let i0Y   := i0Ood + 1
  let i0Pos := i0Ood + 2
  let i0Lam := i0Pos + 1
  let i1Rnd := i0Lam + 2
  let i1Sc  := i1Rnd + 15
  let i1Pos := i1Sc + 2
  let i1Sum := i1Pos + 2
  let (r0, c0, p0) ← levelGenW4_2 8 13 o0.t
    (posGen (bOf4 B 0) 22 5 5 o0.t) (valsGenJoint 22 14)
    (geo.laneAt i0Rnd) (geo.laneAt i0Hi) (geo.laneAt i0Ood)
    (geo.laneAt i0Y) (geo.laneAt i0Pos) (geo.laneAt i0Lam)
    o0 (eLane6 Emit.plan o0.i0) 194 gate
  let s1 ← claimGlue2G rp.val r0 c0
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
  let w1 := glueGW2 w0 r0 c0 p0
  let _ ← finGen4 517 9 5 (posGen (bOf4 B 1) 20 6 3 o1.t)
    (fvGen 20 5 9) fpGenHorner10_5 w1
    (geo.laneAt i1Rnd) (geo.laneAt i1Sc) (geo.laneAt i1Pos)
    (geo.laneAt i1Sum) o1 (eLane6 Emit.plan o1.i0) 64 s1 gate
  pure ()

def reductions : BM (TreeOutC × PureOutE) := do
  let t ← treeG6 18 (geo.laneAt itree) gateC
  let z ← g2Zero ⟨gateC,gateC⟩
  let b ← mkIsB2 z
  let sp ← spG6MultiD8 12 (geo.laneAt isp) gateC
  let l ← ksLinkG6_2 nBlkLeaf4_t8 nBlkPure4_t7 (layEnd (spItemsD8 12) (geo.laneAt isp)) b gateC
  let ty ← ty6_2 (tiOf layLeaf4) (tiOf layPure4) b ainC44 yInC44 ownC44 ownYC44 (geo.laneAt ity) gateC
  pure (t, ⟨b,sp,l,ty⟩)

def signature : BM SigOut := do
  let pre ← gPre sigI4
  qsigW sigI4 pre

/-- Each address triple is fixed by the schedule. Compare its length
    and four digest words directly, without a padded lookup table. -/
def directLinks : BM Unit := do
  let _ ← directTable Emit.plan layout
  let os := Emit.openings
  let _ ← seqAll ((List.range os.length).map fun k =>
    openingLoops4 (eLane6 Emit.plan) layout (bitBase4 os layout k) (os.getD k default))
  seedChk Emit.plan layout

def core : BM Unit := do
  let (t,o) ← reductions
  directLinks
  let _ ← signature
  opening t o layLeaf4 layPure4 ccbC gateC

def measure {α : Type} (name : String) (m : BM α) : IO Nat := do
  let p := Lvm.VF.toProgramF nK 0 m
  let rows := (p.blocks.map fun b => b.size * b.tpl.length).sum
  let cells := (p.blocks.map fun b => b.size * b.tw .K).sum
  IO.println s!"{name} rows={rows} cells={cells} blocks={p.blocks.length}"
  return cells

end Packed674.Unified.Cost
open Packed674.Unified Packed674.Unified.Cost Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm
def main : IO Unit := do
  let entries := (Lvm6.Q.qltEntries6F Emit.plan Cost.layout).length
  unless 1024 < entries && entries ≤ 2048 do throw <| IO.userError "recheck QLT width"
  IO.println s!"chain table entries={entries}"
  let red ← measure "reductions" Cost.reductions
  let _ ← measure "padded-links" (linkProgram4 Emit.plan Emit.openings Cost.layout)
  let links ← measure "direct-links" Cost.directLinks
  let sig ← measure "signature" Cost.signature
  let all ← measure "core" Cost.core
  IO.println s!"shared opening cells={all - red - links - sig}"
  unless all == 293324 && links == 27818 do throw <| IO.userError "unexpected circuit cost"
  let tree ← measure "baseline-tree" famLeaf4
  let node ← measure "baseline-node" (famPure4 layLeaf4 layPure4)
  IO.println s!"baseline cells={tree+node}"
  for states in [3,4,6] do
    let words := all + states*25*2560 + 2052*17 + 597
    IO.println s!"states={states} raw words={words} 20-bit margin={(2^19 : Int) - words} 21-bit margin={(2^20 : Int) - words}"

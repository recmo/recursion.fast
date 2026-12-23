import TerminalCore
import UnifiedTranscript

namespace Packed674.Unified.Terminal
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.Typed Lvm.QSig Lvm.Bits Lvm.BitsTab
open Lvm hiding dot gpow
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Leaf.Dep
set_option autoImplicit false

open Cost
/-- Fixed two-child version of the typed wiring check. Word positions are
    relative to the unified header in the trace, after the initial digest. -/
def wire (tiL tiP : Lvm6.Ty.TInst6) (tx : C2) (v : List C2) (a : ℕ) (gate : Cell) : BM TyOut2C := do
  let z ← g2Zero (ld2 a)
  let o ← g2Const 1 (ld2 a)
  let γ := ld2 (a + 1)
  let γ2 ← g2Mul γ γ z
  let t1 ← g2Mul γ (v.getD 1 z) (v.getD 0 z)
  let st ← g2Mul γ2 (v.getD 2 z) t1
  let rf ← sc2 22 (a + 10) st
  let ry := rf.1.take 21
  let ty := rf.1.getD 21 z
  let vPure := (List.range 4).map fun i ↦ ld2 (a + 318 + 2 * i)
  let vLeaf := (List.range 4).map fun i ↦ ld2 (a + 326 + 2 * i)
  let rv := (List.range 4).map fun i ↦ ld2 (a + 334 + 2 * i)
  let wP ← wGEG z γ γ2 vPure
  let wL ← wGEG z γ γ2 vLeaf
  let ntx ← g2Add o tx
  let nty ← g2Add o ty
  let fac0 ← g2Mul ntx nty z
  let fac1 ← g2Mul tx ty z
  let wg0 ← g2Mul fac0 wP z
  let wg ← g2Mul fac1 wL wg0
  let srv ← g2Sum z rv
  -- Shared 128-entry PUB eq table over ry[0..6], gated by eq(ry[7..9], 0)
  let tab7 ← g2EqTab z [o] (ry.take 7)
  let eMid ← g2Sel z o ((ry.drop 7).take 3) 0
  let kCell : ℕ → C2 := fun w ↦ kC2 (kc w) z.re
  -- The first child takes C, vk and the 90 accumulator limbs.
  let pd0Base ← g2Dot z (
    (tab7.getD 1 z, o) ::
    ((List.range 4).map fun l ↦ (tab7.getD (7 + l) z, kCell (sbC + Lvm6.Q.hdrW (13 + l)))) ++
    ((List.range 4).map fun l ↦ (tab7.getD (11 + l) z, kCell (sbC + Lvm6.Q.hdrW (9 + l)))))
  let pd0Acc ← g2Dot z ((List.range 90).map fun j ↦
    (tab7.getD (15 + j) z, kCell (sbC + Lvm6.Q.hdrW (25 + j))))
  let pd0Raw ← g2Add pd0Acc pd0Base
  let pd0 ← g2Mul eMid pd0Raw z
  -- The second child takes D and vk.
  let pd1Raw ← g2Dot z (
    (tab7.getD 1 z, o) ::
    ((List.range 4).map fun l ↦ (tab7.getD (7 + l) z, kCell (sbC + Lvm6.Q.hdrW (17 + l)))) ++
    ((List.range 4).map fun l ↦ (tab7.getD (11 + l) z, kCell (sbC + Lvm6.Q.hdrW (9 + l)))))
  let pd1 ← g2Mul eMid pd1Raw z
  let selPubL ← g2Sel z o (ry.drop 10) (pubBase tiL / 2 ^ 10)
  let selPubP ← g2Sel z o (ry.drop 10) (pubBase tiP / 2 ^ 10)
  let onesL ← onesSum6 z o ry (onesOf tiL)
  let onesP ← onesSum6 z o ry (onesOf tiP)
  let virt0 ← g2Mul selPubP pd0 onesP
  let virt1 ← g2Mul selPubL pd1 onesL
  let v0w ← g2Mul nty virt0 z
  let virt ← g2Mul ty virt1 v0w
  let zt ← g2Add srv virt
  let m ← g2Mul wg zt z
  let d ← g2Add rf.2 m
  let _ ← g2Assert d gate
  pure ⟨[], rf.1, vPure, vLeaf, rv⟩

def accIn := (List.range 44).map fun i => ld2 (sbC + Q.hdrW (25 + 2*i))
def accValue := ld2 (sbC + Q.hdrW 113)

def typed (a : ℕ) (gate : Cell) : BM TyOut2C := do
  let zo ← zero6_2 a gate
  let wo ← wire (tiOf layLeaf4) (tiOf layPure4) (zo.rx.getD 20 (ld2 a)) zo.abc (aW2 a) gate
  qacc6_both accIn accValue (zo.rx.take 20 ++ wo.ry.take 21)
    wo.vPure wo.vLeaf ownC44 ownYC44 (aA2 a) gate
  pure { wo with rx := zo.rx }

def reduce : BM (TreeOutC × PureOutE) := do
  let t ← treeG6 18 (geo.laneAt itree) gateC
  let b ← g2Const 1 ⟨gateC,gateC⟩
  let sp ← spG6MultiD8 12 (geo.laneAt isp) gateC
  let l ← ksLinkG6_2 nBlkLeaf4_t8 nBlkPure4_t7 (layEnd (spItemsD8 12) (geo.laneAt isp)) b gateC
  let ty ← typed (geo.laneAt ity) gateC
  pure (t, ⟨b,sp,l,ty⟩)

/-- The three four-word digests are C, D and the new data root. The
    adjacent shift cells feed the rate lanes of nodeStmt and leafStmt. -/
def digestParts (I : SigIn) : BSpec :=
  ⟨4, 12, [.shl 8, .shr 56], true,
    fun x => sbC + Q.hdrW (13 + x),
    fun j x => (if x < 4 then I.bcl else if x < 8 then I.bls else I.bh) + 2 * (x % 4) + j,
    noPl, 2, by intros; split_ifs <;> omega⟩

def tagWord : UInt64 := 0x32304857696e5553
def parameters : List UInt64 := [0x14160508c2161102, 0x10101415141b0606, 0x2c080c1802021011, 0]

theorem public_bytes :
    RecursionFast.enc64 tagWord.toNat = "SUniWH02".toUTF8.data.toList ∧
    parameters.flatMap (fun n => RecursionFast.enc64 n.toNat) = parameterBytes.data.toList := by
  decide +kernel

/-- PUB[3..6] names the raw fresh root and PUB[7..10] names A.
    The two statement rows follow the WOTS chain and authentication path. -/
def signedHeader (I : SigIn) : BM SigOut := do
  let pre ← gPre I
  let so ← qsigW I pre
  let g := kc I.flag
  assertEqK (hdrLaneC 0) (w64 tagWord) g
  let _ ← forN 4 fun l => do
    assertEqK (hdrLaneC (115+l)) (w64 (parameters.getD l 0)) g
    assertEq (hdrLaneC (9+l)) (kc (I.vk+l)) g
    assertEq (hdrLaneC (1+l)) (kc (I.cL+l)) g
    assertEq (hdrLaneC (21+l)) (kc (pbC+3+l)) g
  assertEqK (kc I.bn) (w64 (2^25)) g
  assertEqK (kc (I.bn+1)) 0 g
  let p ← getPtr
  let _ ← loop [] (twoLanes pre.1.n 0x4E I.bcl I.bls 0)
  let _ ← loop [] (leafStmtLanes I pre.1.n)
  let _ ← forN 34 fun l => assertEq (kc (p.k+l)) (kc (I.xs + 17*447+l)) g
  let _ ← forN 8 fun l => assertEq (hdrLaneC (1+l)) (kc (I.ys + 4*447+l)) g
  pure so

def beforeOpening : BM (TreeOutC × PureOutE × SigOut) := do
  let (t,o) ← reduce
  directLinks
  let so ← signedHeader sigI4
  pure (t,o,so)

def circuit : BM Unit := do
  let (t,o,_) ← beforeOpening
  opening t o layLeaf4 layPure4 ccbC gateC

def program := Lvm.VF.toProgramF nK 0 circuit

def specs (so : SigOut) : List BSpec :=
  sigSpecsW sigI4 so (fun _ => noPl) ++ [digestParts sigI4] ++
    posSpecs4 Emit.plan Emit.openings Cost.layout

def specification : LSpec :=
  let so := (beforeOpening ⟨nK,0⟩).1.2.2
  let powers := powAnsOf Emit.plan
  { inK := inKInner4, aliasOf := fun _ _ => none,
    auxWords := auxWordsOfInner4 powers (specs so),
    auxOf := auxOfInner4 powers (specs so),
    -- QIn4 names the schedule even when all accesses are direct.
    cst := [(zC, [0]), (qtC, qltData6F Emit.plan Cost.layout)],
    inLanes := inLanesInner4 }

end Packed674.Unified.Terminal

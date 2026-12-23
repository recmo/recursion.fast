import TerminalTrace

namespace Packed674.Unified.Terminal
open RecursionFast LeanVM.Parameters
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.QLink Lvm.Typed Lvm.Bits Lvm.BitsTab Lvm.Q2
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.BitsS Lvm6.Node.Asm
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.Node
open Emit (plan openings)
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

def powers := powAnsOf plan

def powerCheck (lay : Lay) : Bool :=
  decide (powers.length ≤ lay.aux.length) &&
    (powers.zip lay.aux).all fun p ↦ isPowBlkB p.1.2 p.1.1 p.2

theorem powerCheck_sound {lay : Lay} (h : powerCheck lay = true) :
    ∀ a ∈ powers, ∃ bw, powBlk a.2 bw a.1 ∈ lay.aux := by
  intro a ha
  simp only [powerCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨b, hb, hp⟩ := zip_all_exists h.1 h.2 a ha
  simp only [isPowBlkB, Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨blkBw b, ablk_eq hp.1 hp.2 ▸ hb⟩

def constantsCheck (lay : Lay) : Bool :=
  decide (lay.cst = [(zC, [0]), (qtC, Lvm6.Q.qltData6F plan Cost.layout)])

theorem constantsCheck_sound {lay : Lay} (h : constantsCheck lay = true) :
    lay.cst = [(zC, [0]), (qtC, Lvm6.Q.qltData6 plan Cost.layout)] := by
  have h1 := of_decide_eq_true h
  rwa [Lvm6.Q.qltData6F_eq] at h1

def bitsCheck (lay : Lay) : Bool :=
  let aux := lay.aux.toArray
  let rows := bitsRowsOf (specs sigOut)
  decide (powers.length + 2 * rows.length ≤ lay.aux.length) &&
    (rows.zipIdx).all fun ri ↦
      let k := powers.length + 2 * ri.2
      let b1 := aux.getD k default
      let b2 := aux.getD (k + 1) default
      let w := blkBw b1
      decide (b1.l = (boolBlk6 ri.1.1 w ri.1.2).l) &&
        decide (b1.rows.map ARow.ops = (boolBlk6 ri.1.1 w ri.1.2).rows.map ARow.ops) &&
        decide (b2.l = (outBlk6 ri.1.1 w ri.1.2).l) &&
        decide (b2.rows.map ARow.ops = (outBlk6 ri.1.1 w ri.1.2).rows.map ARow.ops)

theorem bitsCheck_sound {lay : Lay} (h : bitsCheck lay = true) :
    ∀ S ∈ specs sigOut, ∀ x < S.n,
      ∃ w, boolBlk6 S w x ∈ lay.aux ∧ outBlk6 S w x ∈ lay.aux := by
  intro S hS x hx
  simp only [bitsCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  have hmem : (S, x) ∈ bitsRowsOf (specs sigOut) :=
    List.mem_flatMap.mpr ⟨S, hS, List.mem_map.mpr ⟨x, List.mem_range.mpr hx, rfl⟩⟩
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
  have hzi : ((S, x), i) ∈ (bitsRowsOf (specs sigOut)).zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hi, heq])
  have hc := hall ((S, x), i) hzi
  simp only [Lvm.M3.toArray_getD] at hc
  obtain ⟨⟨⟨h1l, h1r⟩, h2l⟩, h2r⟩ := hc
  have hk1 : powers.length + 2 * i < lay.aux.length := by omega
  have hk2 : powers.length + 2 * i + 1 < lay.aux.length := by omega
  refine ⟨blkBw (lay.aux.getD (powers.length + 2 * i) default), ?_, ?_⟩
  · rw [← ablk_eq h1l h1r, List.getD_eq_getElem _ _ hk1]
    exact List.getElem_mem hk1
  · rw [← ablk_eq h2l h2r, List.getD_eq_getElem _ _ hk2]
    exact List.getElem_mem hk2


def typedInstance (ly : Lay) : Lvm6.Ty.TInst6 := { tiOf ly with Q := program }

/-- Check the circuit, its static constants, and every auxiliary bit and
    proof-of-work block. This check is independent of the witness. -/
def guard (ly : Lay) : Bool :=
  Gsp.okBX ly program && Gsp.wfBH program && Gsp.twinsOkBH program &&
    Gsp.noE3BH program ly && readdChk6F (typedInstance ly) &&
    powerCheck ly && constantsCheck ly && bitsCheck ly

structure Satisfied (ly : Lay) (z : Nat → FK) : Prop where
  aux : Aux ly
  main : Ok (ctxOf program) (memOf ly z) circuit ⟨nK,0⟩
  rows : ∀ b ∈ ly.aux, ∀ r ∈ b.rows, ARowHolds ly z 0 r

attribute [local irreducible] program circuit specs sigOut Emit.plan

theorem guard_sound {ly : Lay} {z : Nat → FK} (h : guard ly = true)
    (one : z ly.one = 1) (good : Lvm6.Ty.WiringRelE program ly z) : Satisfied ly z := by
  simp only [guard,Gsp.okBX_eq,Gsp.wfBH_eq,Gsp.twinsOkBH_eq,Gsp.noE3BH_eq,
    readdChk6F_eq,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨lay,_⟩,wf⟩,twins⟩,scalar⟩,rd⟩,pow⟩,fixed⟩,bits⟩ := h
  have he := noE3B_sound scalar
  refine ⟨⟨powerCheck_sound pow, constantsCheck_sound fixed, bitsCheck_sound bits⟩,?_,?_⟩
  · exact segs_of_wiringRelE circuit nK 0 (typedInstance ly) z (by unfold typedInstance program; rfl)
      lay (wfB_sound wf) (twinsOkB_sound twins) he rd one good
  · exact fun _ hb _ hr => blkRows_of_wiringRelE (typedInstance ly) z lay he one good hb _ hr

end Packed674.Unified.Terminal

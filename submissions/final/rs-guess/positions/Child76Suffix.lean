import Child76Segments

-- Specialization of the generic terminal phases in SparsePack014.
namespace Trial.Entry.Child76.Refine
open Packed674 Packed674.Unified Packed674.Unified.Terminal
open Trial.Replay (plan)
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 30000
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost (geo itree isp ity iring iopen)
def address (k : ℕ) := DynamicMatrix.Child.geometry.laneAt (iopen+k)
def row0 := Auth.openings.getD 0 default
def row1 := Auth.openings.getD 1 default
def firstRounds := rep4 7 [.E 4,.G 16,.D 1]
def lastRounds := rep4 6 [.E 4,.G 16,.D 1]
def lastSum := rep4 9 (rnd4 2 2)
def hiCursor := (walkPlan4Sim shape76.levels openCursor firstRounds).2
def cap1Cursor := (walkPlan4Sim shape76.levels hiCursor [.E 7,.B]).2
def oodCursor := (stepPlan4 shape76.levels cap1Cursor (.cap4 1)).2
def pos0Cursor := (walkPlan4Sim shape76.levels oodCursor [.D 30,.E 2]).2
def lamCursor := (stepPlan4 shape76.levels pos0Cursor (.pos 0 20)).2
def row0Cursor := (walkPlan4Sim shape76.levels lamCursor [.G 16]).2
def lastCursor := (stepPlan4 shape76.levels row0Cursor (.open4 0)).2
def scCursor := (walkPlan4Sim shape76.levels lastCursor lastRounds).2
def pos1Cursor := (walkPlan4Sim shape76.levels scCursor [.E 518,.B]).2
def row1Cursor := (stepPlan4 shape76.levels pos1Cursor (.pos 1 20)).2
def sumCursor := (stepPlan4 shape76.levels row1Cursor (.open4 1)).2

theorem suffix_schedule : shape76.openPart2 =
    firstRounds ++ ([.E 7,.B] ++ (.cap4 1 :: ([.D 30,.E 2] ++ (.pos 0 20 ::
    ([.G 16] ++ (.open4 0 :: (lastRounds ++ ([.E 518,.B] ++ (.pos 1 20 ::
    .open4 1 :: (lastSum ++ [])))))))))) := by decide +kernel

set_option maxHeartbeats 3200000 in
theorem suffix_geometry :
    row0.t = 31 ∧ row0.h = 22 ∧ row0.per = 5 ∧ row0.row = 776 ∧ row0.pd0 + 7 ≤ plan.length ∧
    1 ≤ row0.pd0 ∧ (plan.getD row0.pd0 default).len = 72 ∧
    (∀ i : Fin 7, 1 ≤ i.val → (plan.getD (row0.pd0+i.val) default).len = 32) ∧
    row1.t = 20 ∧ row1.h = 20 ∧ row1.per = 6 ∧ row1.row = 1024 ∧ row1.pd0 + 4 ≤ plan.length ∧
    1 ≤ row1.pd0 ∧ (plan.getD row1.pd0 default).len = 40 ∧
    (∀ i : Fin 4, 1 ≤ i.val → (plan.getD (row1.pd0+i.val) default).len = 32) ∧
    (shape76.levels.getD 1 default).ht = 20 ∧ (shape76.levels.getD 1 default).leafB / 8 = 128 ∧
    (shape76.levels.getD 0 default).draws - 1 = 6 ∧ (shape76.levels.getD 1 default).draws - 1 = 3 ∧
    laneW4 plan openCursor = address 0 ∧ laneW4 plan hiCursor = address 21 ∧
    laneW4 plan oodCursor = address 24 ∧ address 25 = address 24 + 9 * 30 ∧
    laneW4 plan pos0Cursor = address 26 ∧ address 26 = eLane6 plan row0.pd0 + 5 + 4 ∧
    laneW4 plan lamCursor = address 27 ∧ laneW4 plan lastCursor = address 29 ∧
    laneW4 plan scCursor = address 47 ∧ laneW4 plan pos1Cursor = address 49 ∧
    address 49 = eLane6 plan row1.pd0 + 5 + 0 ∧ laneW4 plan sumCursor = address 51 := by
  decide +kernel

end Trial.Entry.Child76.Refine

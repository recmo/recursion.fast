import UnifiedUnpack
import UnifiedCertificate
import JointXTerminal

namespace Packed674.Unified.Emit
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Out Packed674.Machine LeanVM.Parameters Lvm6.Balanced
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674.JointInner.View (endProgram end_resources)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

def finishUnary : XIR := .seq (normalization 0) (.seq install (.seq unpack emit))
def terminal : XIR := endProgram finishUnary

attribute [local irreducible] normalization install unpack emit

theorem finish_static (t : Nat) :
    SafeStage finishUnary ∧ outs finishUnary t ≤ outCap ∧ sizeIR finishUnary ≤ 124908 ∧
    Lvm.X.cost finishUnary t ≤ 832000000000 := by
  obtain ⟨wf,nl,no,sz,ct⟩ := normalization_static 0 t
  obtain ⟨a,b,c,d,e⟩ := install_static t
  obtain ⟨ew,en,ec,eo⟩ := bounded t
  have uw : WF unpack := by unfold unpack; exact ⟨XB.wf_unpackIR _ _,XB.wf_unpackIR _ _⟩
  have un : NoLoopT unpack := by unfold unpack; exact ⟨XB.noLoopT_unpackIR _ _,XB.noLoopT_unpackIR _ _⟩
  have fixed : NoLoopT finishUnary := ⟨nl,b,un,en⟩
  refine ⟨⟨⟨wf,a,uw,ew⟩,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' fixed s⟩,?_,?_,?_⟩
  · simp only [finishUnary,outs,no_outputs _ _ no,no_outputs _ _ c,unpack,XB.outs_unpackIR,zero_add]
    exact eo
  · simp only [finishUnary,sizeIR,sz,unpack,XB.sizeIR_unpackIR,measured.1]
    omega
  · have bd : 57176+32*(Basis.conversionCost 0+1) ≤ 831000000000 := by decide
    rw [finishUnary,Lvm.X.cost,Lvm.X.cost,Lvm.X.cost,ct,ec,unpack,Lvm.X.cost,XB.cost_unpackIR,XB.cost_unpackIR]
    unfold XB.halfStrideB
    exact (Nat.add_le_add (Nat.add_le_add bd (Nat.add_le_add (Nat.add_le_add e (le_refl _)) (le_refl _))) (le_refl _)).trans (by decide)

/-- The development harness also checks the previous packed reader. The
    shorter unary schedule removes 116 statements from its chain scanner.
    The kernel recomputes the exact size in either build. -/
def terminalWords : Nat :=
  if Packed674.Front.packedSize = 6208 then 454013 else 454129

theorem terminal_size : sizeIR terminal = terminalWords := by decide +kernel

theorem total_size : (Machine.machine terminal).body.size = terminalWords + 560735 := by
  rw [Machine.program_words,terminal_size]

theorem resources : TerminalOk terminal ∧ sizeIR terminal ≤ 487841 :=
  ⟨(end_resources finishUnary finish_static).1,by rw [terminal_size]; decide⟩

end Packed674.Unified.Emit

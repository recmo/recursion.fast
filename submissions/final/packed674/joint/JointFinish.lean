import JointNodeOut

namespace Packed674.JointInner.Emit
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Out JointParts Packed674.Machine LeanVM.Parameters Lvm6.Balanced
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 8000

theorem pieces {P : List Q.PE6} {sp : Plan4OutSpec} (ok : plan4OutOk P sp = true) (b : Nat) :
    WF (body sp b) ∧ NoLoopT (body sp b) ∧ WF (runSegIR b (entries sp)) ∧
    NoLoopT (runSegIR b (entries sp)) := by
  have f := plan4OutFacts_of_ok ok
  have hd : depthSeg (entries sp) ≤ 9 := by
    have := f.hDTr
    change max 0 (depthSeg (entries sp)) ≤ 9 at this
    omega
  exact ⟨⟨wf_runSegIR _ _ f.hDPre, wf_open4OutIR .., wf_runSegIR _ _ f.hDMid,
    wf_open4OutIR .., wf_runSegIR _ _ f.hDPost⟩,
    ⟨noLoopT_runSegIR ..,noLoopT_open4OutIR ..,noLoopT_runSegIR ..,noLoopT_open4OutIR ..,
      noLoopT_runSegIR ..⟩,wf_runSegIR _ _ hd,noLoopT_runSegIR ..⟩

theorem safe_node : WF nodeOut ∧ NoLoopT nodeOut := by
  obtain ⟨a,b,c,d⟩ := pieces plan4OutOk_pure4 sourceA
  obtain ⟨e,f,g,h⟩ := pieces plan4OutOk_leaf4 sourceB
  have wf : WF emit :=
    ⟨wf_emit6IR _,wf_emit6IR _,a,e,wf_emit6IR _,c,g,wf_outCpIR ..⟩
  have lit (w : Word) : NoLoopT (emit6IR w) := ⟨trivial,trivial⟩
  have nl : NoLoopT emit :=
    ⟨lit _,lit _,b,f,lit _,d,h,noLoopT_outCpIR ..⟩
  exact ⟨⟨wf_emit6IR _,wf_tcp6IR ..,wf_leafStmtIRConst ..,XB.wf_unpackIR ..,XB.wf_unpackIR ..,wf,wf⟩,
    ⟨lit _,by simp [tcp6IR,tcp6Body,NoLoopT],noLoopT_leafStmtIRConst ..,XB.noLoopT_unpackIR ..,
      XB.noLoopT_unpackIR ..,nl,nl⟩⟩

theorem constant_cost (p : XIR) (t : Nat) (h : NoLoopT p) :
    Lvm.X.cost p t = Lvm.X.cost p 0 ∧ outs p t = outs p 0 := by
  induction p with
  | seq p q a b | ite _ p q a b =>
    simp only [NoLoopT] at h
    simp only [Lvm.X.cost,outs,(a h.1).1,(a h.1).2,(b h.2).1,(b h.2).2,and_self]
  | loopK _ _ _ p ih => simp only [Lvm.X.cost,outs,(ih h).1,(ih h).2,and_self]
  | loopT _ _ _ _ _ => exact False.elim h
  | _ => exact ⟨rfl,rfl⟩

theorem measured :
    sizeIR nodeOut = 32972 ∧ Lvm.X.cost nodeOut 0 = 6804112 ∧ outs nodeOut 0 = 156781 := by
  decide +kernel

def finishJoint : XIR := .seq (normalization 0) (.seq install nodeOut)

attribute [local irreducible] normalization install nodeOut decodeWit

theorem finish_static (t : Nat) :
    SafeStage finishJoint ∧ outs finishJoint t ≤ outCap ∧ sizeIR finishJoint ≤ 124908 ∧
    Lvm.X.cost finishJoint t ≤ 832000000000 := by
  obtain ⟨wf,nl,no,sz,ct⟩ := normalization_static 0 t
  obtain ⟨a,b,c,d,e⟩ := install_static t
  have fixed : NoLoopT finishJoint := ⟨nl,b,safe_node.2⟩
  obtain ⟨nm,cm,om⟩ := measured
  obtain ⟨cf,of'⟩ := constant_cost _ t safe_node.2
  refine ⟨⟨⟨wf,a,safe_node.1⟩,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' fixed s⟩,?_,?_,?_⟩
  · rw [finishJoint,outs,outs,no_outputs _ _ no,no_outputs _ _ c,of',om]; decide
  · decide +kernel
  · rw [(constant_cost _ t fixed).1]
    decide +kernel

theorem finish_sem (I : Array Word) (s : St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (empty : s.o = #[]) (x : Hdr) (header : OutputHeader I x) (q : Stack) (T : Tup E2 4)
    (hd : DegLE (Recovery.degree 0) T) (atMem : DecodedAt 0 T s.M) (children : Children T q) :
    decodeWit (semXIR I finishJoint s).o.toList = some (output x q) := by
  let a := semXIR I (normalization 0) s
  let b := semXIR I install a
  obtain ⟨ha,data,_⟩ := normalization_sem 0 T I s hs hz hd atMem
  have size : XB.mem6B ≤ a.M.size := by unfold a; rw [size_sem]; exact hz
  have child : ChildData q a.M := by
    intro i hi j hj
    exact (data _ (by omega : 20+i < 32) _ (by
      change 4*j+3 < 32768
      omega)).trans (children i hi j hj)
  obtain ⟨hb,heap⟩ := install_sem q I a ha size child
  have room : XB.mem6B ≤ b.M.size := by unfold b; rw [size_sem]; exact size
  have no : b.o.toList = [] := by
    unfold b a
    rw [sem_o _ _ _ (install_static 0).2.2.1,sem_o _ _ _ (normalization_static 0 0).2.2.1,empty]
  have eq := node_sem I b hb room x header _ heap
  have pad : output x (padded q) = output x q := congrArg joined (padded_wit q x)
  rw [no,List.nil_append,pad] at eq
  unfold b a at eq
  rw [finishJoint,semXIR_seq,semXIR_seq,eq]
  exact node_decode x q

end Packed674.JointInner.Emit

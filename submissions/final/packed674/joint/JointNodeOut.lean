import JointEmit
import PackedBundle0338

namespace Packed674.JointInner.Emit
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Out Packed674.Machine
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 40000

def nodeOut : XIR :=
  .seq (emit6IR (toWord 1))
  (.seq (tcp6IR 10 4)
  (.seq (leafStmtIRConst 6 (toWord 131072))
  (.seq (XB.unpackIR XB.tBA sourceA)
  (.seq (XB.unpackIR XB.tBB sourceB)
        (.seq emit emit)))))

def joined : Wit → Wit
  | .node a b l r =>
    let s := fromTrace l.tr r.tr l.σ
    .node a b s s
  | w => w

theorem node_sem (I : Array Word) (s : St) (hM : Inv s.M)
    (hroom : XB.mem6B ≤ s.M.size) (x : Hdr) (hdr : OutputHeader I x)
    (q : Stack) (heap : XB.HeapHoldsB s.M q) :
    (semXIR I nodeOut s).o.toList = s.o.toList ++ witWords (output x q) := by
  let h := x.h
  have hh := hdr.leaf
  have hc := hdr.child
  simp only [nodeOut, semXIR_seq]
  obtain ⟨e1, f1⟩ := emit6IR_sem I s hM (toWord 1)
  have i1 := inv_sem I (wf_emit6IR (toWord 1)) hM
  have z1 := size_sem I (emit6IR (toWord 1)) s
  have g1 : ∀ x, regs ≤ x → rd (semXIR I (emit6IR (toWord 1)) s).M x = rd s.M x :=
    fun x hx => f1 x (by simp only [oW6, regs] at hx ⊢; omega)
  generalize semXIR I (emit6IR (toWord 1)) s = s1 at e1 i1 z1 g1
  obtain ⟨e2, f2, i2, -⟩ := tcp6IR_sem I s1 i1 (a := 10) (n := 4) (by norm_num)
  have z2 := size_sem I (tcp6IR 10 4) s1
  have g2 : ∀ x, regs ≤ x → rd (semXIR I (tcp6IR 10 4) s1).M x = rd s1.M x :=
    fun x hx => f2 x (by simp only [oW6, regs] at hx ⊢; omega) (by simp only [oP6, regs] at hx ⊢; omega)
      (by simp only [oN6, regs] at hx ⊢; omega) (by simp only [oC6, regs] at hx ⊢; omega)
      (by simp only [cTmp, regs] at hx ⊢; omega)
  generalize semXIR I (tcp6IR 10 4) s1 = s2 at e2 i2 z2 g2
  obtain ⟨e3, g3⟩ := leafStmtIRConst_sem I s2 i2 h 131072 hh (by decide) (by decide)
  have i3 := inv_sem I (wf_leafStmtIRConst 6 (toWord 131072)) i2
  have z3 := size_sem I (leafStmtIRConst 6 (toWord 131072)) s2
  generalize semXIR I (leafStmtIRConst 6 (toWord 131072)) s2 = s3 at e3 i3 z3 g3
  have G3 : ∀ x, regs ≤ x → rd s3.M x = rd s.M x := fun x hx => (g3 x hx).trans ((g2 x hx).trans (g1 x hx))
  have hsz3 : sourceA + XB.halfStrideB ≤ s3.M.size := by rw [z3, z2, z1]; exact le_trans (by decide) hroom
  obtain ⟨u4a, u4b, i4, o4⟩ := XB.unpackIR_sem I s3 i3 (src := XB.tBA) (dst := sourceA)
    (by decide) (by decide) (by decide) (by decide) hsz3 (Or.inr (by decide))
  have z4 := size_sem I (XB.unpackIR XB.tBA sourceA) s3
  generalize semXIR I (XB.unpackIR XB.tBA sourceA) s3 = s4 at u4a u4b i4 o4 z4
  obtain ⟨u5a, u5b, i5, o5⟩ := XB.unpackIR_sem I s4 i4 (src := XB.tBB) (dst := sourceB)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [z4,z3,z2,z1]; exact le_trans (by decide) hroom) (Or.inr (by decide))
  generalize semXIR I (XB.unpackIR XB.tBB sourceB) s4 = s5 at u5a u5b i5 o5
  have ra : ∀ j < XB.halfStrideB, lanes sourceA s5.M j = XB.unpackRd s.M XB.tBA j := by
    intro j hj
    unfold lanes XB.unpackRd
    rw [u5b _ (by unfold sourceA tB6 regs; omega) (Or.inl (by unfold sourceB sourceA; omega)), u4a j hj,
        G3 _ (by unfold XB.tBA regs; omega), G3 _ (by unfold XB.tBA regs; omega)]
  have rb : ∀ j < XB.halfStrideB, lanes sourceB s5.M j = XB.unpackRd s.M XB.tBB j := by
    intro j hj
    have low : ∀ k < 2 * XB.halfStrideB, rd s4.M (XB.tBB + k) = rd s.M (XB.tBB + k) := by
      intro k hk
      rw [u4b _ (by unfold XB.tBB regs; omega)
        (Or.inl (by simp only [sourceA,tB6,XB.tBB,XB.halfStrideB] at hk ⊢; omega)),
        G3 _ (by unfold XB.tBB regs; omega)]
    unfold lanes XB.unpackRd
    rw [u5a j hj, low _ (by omega), Nat.add_assoc, low _ (by omega), ← Nat.add_assoc]
  have ta := readTrace6_congr (blkLens pure4OutSpec.trBlks) (W := lanes sourceA s5.M)
    (W' := XB.unpackRd s.M XB.tBA) (fun j hj => ra j (by
      have ht : 6 + lanesOf (blkLens pure4OutSpec.trBlks) = 19758 :=
        (plan4OutFacts_of_ok plan4OutOk_pure4).hTot
      unfold XB.halfStrideB; omega))
  have tb := readTrace6_congr (blkLens leaf4OutSpec.trBlks) (W := lanes sourceB s5.M)
    (W' := XB.unpackRd s.M XB.tBB) (fun j hj => rb j (by
      have ht : 6 + lanesOf (blkLens leaf4OutSpec.trBlks) = 27024 :=
        (plan4OutFacts_of_ok plan4OutOk_leaf4).hTot
      unfold XB.halfStrideB; omega))
  have sg : sigOf (rd s5.M) XB.sBInner4 = sigOf (XB.unpackRd s.M XB.tBA) (15 * 2 ^ 11) := by
    apply sigOf_congr
    intro j hj
    rw [show XB.sBInner4 + j = sourceA + (15*2^11+j) by unfold XB.sBInner4 sourceA tB6; omega]
    exact ra _ (by unfold XB.halfStrideB; omega)
  have joinedEq := congrArg joined (XB.out_witOfB heap x)
  have eq : Wit.node x.c' (leafStmt x.h x.n.toNat) (signedAt s5.M) (signedAt s5.M) = output x q := by
    unfold signedAt
    rw [ta,tb,sg]
    exact joinedEq
  obtain ⟨emitEq,_,_⟩ := (packet_writer.seq packet_writer).run I s5 i5
  rw [semXIR_seq] at emitEq
  rw [emitEq,o5,o4,e3,e2,e1,hc,← hdr.count,← eq]
  simp only [witWords, List.append_assoc, List.cons_append, List.nil_append,h]


theorem fits (q : Stack) : (packet q).Fits := by
  have a := XB.childB0_fits q
  have b := XB.childB1_fits q
  refine ⟨?_,?_,?_,a.2.2.2⟩
  · change ("SJoint01".toUTF8 ++ Link4.reassemble4 planPure4_t7 (streamA q) ++
      Link4.reassemble4 planLeaf4_t8 (streamB q)).size < 2 ^ 64
    simp only [streamA,streamB,NodeB.wsB0,NodeB.wsB1,decode6_pure4_eq,decode6_leaf4_eq,
      ByteArray.size_append]
    generalize (fun j => if j < 19771 then BF64.toBitVec
      (Tower32.unpackStack32 q (29 * 2 ^ 15 + j)) else BF64.toBitVec 0) = wa
    generalize (fun j => if j < 27072 then BF64.toBitVec
      (Tower32.unpackStack32 q (30 * 2 ^ 15 + j)) else BF64.toBitVec 0) = wb
    obtain ⟨ea,na,_,_⟩ := JointParts.words plan4OutOk_pure4 wa
    obtain ⟨eb,nb,_,_⟩ := JointParts.words plan4OutOk_leaf4 wb
    have sz (p : ByteArray) : p.size = p.data.toList.length := by simp
    rw [sz "SJoint01".toUTF8,sz (Link4.reassemble4 _ _),sz (Link4.reassemble4 _ _),
      ea,eb,wordsBytes_length,wordsBytes_length,na,nb]
    decide
  · change (streamA q ++ streamB q).length < 2 ^ 64
    simp only [streamA,streamB,NodeB.wsB0,NodeB.wsB1,decode6_pure4_eq,decode6_leaf4_eq,
      List.length_append,readTrace6,List.length_cons,List.length_map,length_walk]
    decide
  · intro e he
    rcases List.mem_append.mp he with ha | hb
    · exact a.2.2.1 e ha
    · exact b.2.2.1 e hb

theorem node_decode (x : Hdr) (q : Stack) :
    decodeWit (witWords (output x q)) = some (output x q) :=
  decodeWit_witWords _ ⟨fits q,fits q⟩

end Packed674.JointInner.Emit

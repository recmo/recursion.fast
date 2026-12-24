import JointEmit
namespace Packed674.JointInner
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Replay Lvm6 Lvm6.X Lvm6.Q Lvm6.CompactB
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Out Lvm6.Inner4Ary.Link4
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000

def pairAt (q : Stack) : Pair :=
  ⟨reassemble4 planPure4_t7 (streamA q), reassemble4 planLeaf4_t8 (streamB q)⟩

private theorem parse_append (l r : ByteArray) (hl : l.size = 95800) (hr : r.size = 129448)
    (h : valid ⟨l,r⟩ = true) :
    parse ("SJoint01".toUTF8 ++ l ++ r) = some ⟨l,r⟩ := by
  let t := "SJoint01".toUTF8
  have ht : t.size = 8 := by decide
  have htl : (t ++ l).size = 95808 := by rw [ByteArray.size_append,ht,hl]
  have first : (t ++ l ++ r).extract 0 8 = t := by
    rw [ByteArray.extract_append_left_exact _ _ _ _ (by omega),
        ByteArray.extract_append_left_exact _ _ _ _ (by omega),← ht,ByteArray.extract_zero_size]
  have left : (t ++ l ++ r).extract 8 95808 = l := by
    rw [ByteArray.extract_append_left_exact _ _ _ _ (by omega),
        ByteArray.extract_append_right_exact _ _ _ _ (by omega),ht,
        show 95808 - 8 = l.size by omega,ByteArray.extract_zero_size]
  have right : (t ++ l ++ r).extract 95808 225256 = r := by
    rw [ByteArray.extract_append_right_exact _ _ _ _ (by omega),htl,
        show 225256 - 95808 = r.size by omega,ByteArray.extract_zero_size]
  have len : (t ++ l ++ r).size = 225256 := by rw [ByteArray.size_append,htl,hr]
  change parse (t ++ l ++ r) = _
  unfold parse
  rw [len,first,left,right]
  simp [h,t]

private theorem prefix_fields {π : Proof} {H rest : List UInt8}
    (eq : bl π = H ++ rest) (len : 88 ≤ H.length) (magic : H.take 8 = magicInner4) :
    isS π = true ∧ Cert.isB π = false ∧ u64At π 8 = le8 H 8 ∧
    digestAt π 24 = dig32 H 24 ∧ digestAt π 56 = dig32 H 56 := by
  have get (i : Nat) (hi : i < 88) : π.get! i = H.getD i 0 := by
    rw [get!_bl, eq, List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega)]
  have mg (i : Nat) (hi : i < 8) : π.data.getD i 0 = magicInner4.getD i 0 := by
    rw [← magic,List.getD_eq_getElem?_getD,List.getElem?_take,ite_eq_left hi]
    exact get i (by omega)
  refine ⟨by rw [isS,mg 0 (by decide)]; decide,by rw [Cert.isB,mg 7 (by decide)]; decide,?_,?_,?_⟩
  · show (Lvm.laneAt π 8).toNat = _
    rw [Lvm.VEq.toNat_laneAt]
    simp (disch := decide) only [le8,Fin.sum_univ_eight,List.range_succ,List.range_zero,
      List.nil_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.map_append,List.sum_append,get]
    norm_num
  all_goals
    apply Vector.ext
    intro i hi
    simp only [digestAt,dig32,Vector.getElem_ofFn]
    exact get _ (by omega)

theorem sizes (q : Stack) :
    (pairAt q).left.size = 95800 ∧ (pairAt q).right.size = 129448 ∧
    (streamA q).length = 886 ∧ (streamB q).length = 1226 := by
  simp only [pairAt,streamA,streamB,NodeB.wsB0,NodeB.wsB1,decode6_pure4_eq,decode6_leaf4_eq]
  generalize (fun j => if j < 19771 then BF64.toBitVec
    (Tower32.unpackStack32 q (29 * 2 ^ 15 + j)) else BF64.toBitVec 0) = wa
  generalize (fun j => if j < 27072 then BF64.toBitVec
    (Tower32.unpackStack32 q (30 * 2 ^ 15 + j)) else BF64.toBitVec 0) = wb
  obtain ⟨ea,na,_,la⟩ := JointParts.words plan4OutOk_pure4 wa
  obtain ⟨eb,nb,_,lb⟩ := JointParts.words plan4OutOk_leaf4 wb
  have sz (p : ByteArray) : p.size = p.data.toList.length := by simp
  rw [sz,sz (reassemble4 _ _),ea,eb,wordsBytes_length,wordsBytes_length,na,nb,la,lb]
  decide

theorem parse_headers (q : Stack) (vk a b : Digest) (ha : ChildHdr4 true vk a (streamA q))
    (hb : ChildHdr4 false vk b (streamB q)) :
    parse (packet q).π = some (pairAt q) ∧ (pairAt q).a = a ∧ (pairAt q).b = b := by
  obtain ⟨hl,hl0,hl1,hp,hp0,hp1⟩ := plans4_hdr_entries
  obtain ⟨_,pa⟩ := bl_reassemble4_hdr (streamA q) _ hp hp0 ⟨_,hp1⟩
  obtain ⟨_,pb⟩ := bl_reassemble4_hdr (streamB q) _ hl hl0 ⟨_,hl1⟩
  have al : 88 ≤ (hdrOf6 (streamA q)).length := by
    have hw : hashedLen6 planPure4_t7 ≤ 8 * (NodeB.wsB0 q).length := by
      rw [plans4_verified.2.2.2.2.2.2.1,NodeB.wsB0,List.length_map,List.length_range]; decide
    rw [hdrOf6,List.length_drop,bl_size,streamA,qOf_size6 _ _ hp (hB6 hw hp),hp1]; decide
  have blen : 88 ≤ (hdrOf6 (streamB q)).length := by
    have hw : hashedLen6 planLeaf4_t8 ≤ 8 * (NodeB.wsB1 q).length := by
      rw [plans4_verified.2.1,NodeB.wsB1,List.length_map,List.length_range]; decide
    rw [hdrOf6,List.length_drop,bl_size,streamB,qOf_size6 _ _ hl (hB6 hw hl),hl1]; decide
  simp only [ChildHdr4,Bool.false_eq_true,ite_true,ite_false] at ha hb
  obtain ⟨sa,na,ma,da,xa⟩ := prefix_fields pa al ha.1
  obtain ⟨sb,nb,mb,db,_⟩ := prefix_fields pb blen hb.1
  refine ⟨parse_append _ _ (sizes q).1 (sizes q).2.1 ?_,?_,?_⟩
  · rcases ha.2.2.1 with h|h <;> simp [valid,sa,sb,na,nb,ma,mb,h,hb.2.2.1]
  · simp only [pairAt,Pair.a,xa,da,ha.2.2.2.2]
  · simp only [pairAt,Pair.b,db,hb.2.2.2.2.2,hb.2.2.2.1]

end Packed674.JointInner

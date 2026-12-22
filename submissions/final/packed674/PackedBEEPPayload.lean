import CompactBVerify
import PackedBEEPTrail

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.Balanced Adaptive
open Machine Machine.Future Wire Lvm6.CompactB
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 7000

def payload (j : Nat) (q : ByteArray) :=
  q.extract (q.size-8-(10+j)*16) (q.size-8)

def pending (j : Nat) (q : ByteArray) :=
  q.extract 32 (q.size-8-(10+j)*16)

variable {n m j : Nat} {e : Round n} {L t : Log} {c u : Cursor} {ss : Array Packed674.Sample}

theorem slices (a v nonce : ByteArray) (d : Digest) (hv : v.size = (10+j)*16) (hn : nonce.size = 8) :
    let q := digestBytes d ++ ((a ++ v) ++ nonce)
    pending j q = a ∧ payload j q = v := by
  let z := digestBytes d
  have hz : z.size = 32 := d.size_toArray
  have b : (z ++ (a ++ v ++ nonce)).size-8 = z.size+a.size+v.size := by
    simp only [ByteArray.size_append]; omega
  have f : (z ++ (a ++ v ++ nonce)).size-8-(10+j)*16 = z.size+a.size := by rw [b]; omega
  change (z ++ (a ++ v ++ nonce)).extract 32 _ = a ∧ (z ++ (a ++ v ++ nonce)).extract _ _ = v
  rw [f,b,←hz]
  constructor
  · rw [ByteArray.extract_append_right_exact _ _ _ _ le_rfl,Nat.sub_self,Nat.add_sub_cancel_left,
      ByteArray.extract_append_left_exact _ _ _ _ (by rw [ByteArray.size_append]; omega),
      ByteArray.extract_append_left_exact _ _ _ _ le_rfl,ByteArray.extract_zero_size]
  · rw [ByteArray.extract_append_right_exact _ _ _ _ (by omega),Nat.add_sub_cancel_left,
      Nat.add_assoc,Nat.add_sub_cancel_left,ByteArray.extract_append_left_exact _ _ _ _ (by rw [ByteArray.size_append]),
      ByteArray.extract_append_right_exact _ _ _ _ le_rfl,Nat.sub_self,Nat.add_sub_cancel_left,
      ByteArray.extract_zero_size]

theorem Round.Layout.decode (h : e.Layout L j c u ss) :
    pending j e.segment.query = c.pending ∧
    BEEP.data e.data.cs.toArray (BEEP.payload j e.segment.query) = e.data := by
  obtain ⟨v,r,hv,hr,he,hd⟩ := h.payload
  rw [he,hd]
  obtain ⟨a,b⟩ := slices c.pending v r c.st hv hr
  rw [b]
  exact ⟨a,by simp only [BEEP.data,Array.toArray_toList]⟩

def restore (j : Nat) (cs : List Packed674.Sample) (s : Segment (n+2)) : Round n :=
  ⟨data cs.toArray (payload j s.query),s,val (s.draw 0),val (s.draw 1),rfl⟩

theorem Round.Layout.restores (h : e.Layout L j c u ss) :
    restore j e.data.cs e.segment = e := by
  have a : val (e.segment.draw 0) = e.a := FE2.toE2_injective (congrArg Prod.fst e.pair).symm
  have b : val (e.segment.draw 1) = e.b := FE2.toE2_injective (congrArg Prod.snd e.pair).symm
  unfold restore
  simp only [h.decode.2,a,b]

theorem Round.Layout.later (h : e.Layout L j c u ss) (hsize : c.pending.size = 16) (hj : j ≤ 3)
    {prev : Segment (m+1)} (fin : Finish L prev.query c.st prev.draw) (hist : History L prev.query t) :
    History L e.segment.query (trail prev.query t prev.draw) := by
  obtain ⟨v,r,hv,hr,he,_⟩ := h.payload
  rw [he]
  refine fin.history hist ?_ (by omega)
  simp only [ByteArray.size_append,hsize,hv,hr,
    show (digestBytes c.st).size = 32 from c.st.size_toArray,queryCap]
  omega

end
end Packed674.BEEP

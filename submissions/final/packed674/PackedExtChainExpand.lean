import PackedExtChainSlots

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Packed674.Front
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

theorem loop_eq (π : Proof) (hp : 6224 ≤ π.size)
    (xs : List Slot) (w bit : Nat) (out : ByteArray) (last : UnpackState)
    (f : Slot → UnpackState → Option (ForInStep UnpackState))
    (ok : validBody xs w bit) (loop : forIn xs (out,8*w,bit) f = some last)
    (step : ∀ tag n o off b z, f (tag,n) (o,off,b) = some z →
      z = .yield (if tag = 0 then (o ++ π.extract off (off+8*n),off+8*n,b)
        else (pushU64LE o (extractBitsU64 (stream π) b n),off,b+n))) :
    last.1 = out ++ concatBytes ((bodySlots xs w bit).map (unpack π)) := by
  induction xs generalizing w bit out with
  | nil =>
    rw [List.forIn_nil] at loop
    cases loop
    simp [bodySlots,concatBytes]
  | cons x xs ih =>
    obtain ⟨tag,n⟩ := x
    rw [List.forIn_cons] at loop
    obtain ⟨z,hz,h⟩ := Option.bind_eq_some_iff.mp loop
    rw [step _ _ _ _ _ _ hz] at h
    simp only [validBody,bodySlots] at ok ⊢
    by_cases h0 : tag = 0
    · simp only [ite_eq_left h0,Bool.and_eq_true,decide_eq_true_eq] at h ok ⊢
      rw [show 8*w+8*n = 8*(w+n) by omega] at h
      rw [ih (w+n) bit _ ok.2 h,List.map_append,concatBytes_append,raw_eq π w n (by omega),
        Nat.mul_add,ByteArray.append_assoc]
    · simp only [ite_eq_right h0,Bool.and_eq_true,decide_eq_true_eq] at h ok ⊢
      obtain ⟨⟨hw,fit,al,sp⟩,rest⟩ := ok
      rw [ih w (bit+n) _ rest h,pushU64LE_eq,ByteArray.append_assoc,
        ← nonce_eq π hp bit n hw fit al sp]
      rfl

theorem expanded (π front : Proof) (h : expand π = some front) :
    front = frontHeader π ++ concatBytes ((bodySlots bodySpec 103 0).map (unpack π)) := by
  have hp := (expand_prefix h).1
  simp only [expand,bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,v,loop,_,_,he⟩ := h
  change some v.1 = some front at he
  cases he
  rw [← Array.forIn_toList] at loop
  apply loop_eq π hp _ _ _ _ _ _ body_valid loop
  intro tag n o off b z hz
  dsimp only at hz
  split at hz
  next h0 =>
    rw [ite_eq_left (beq_iff_eq.mp h0)]
    cases hz
    rfl
  next h0 =>
    rw [ite_eq_right (fun he => h0 (beq_iff_eq.mpr he))]
    simp only [guard] at hz
    split at hz
    · cases hz; rfl
    · cases hz

theorem header_eq (π : Proof) (hp : 6224 ≤ π.size) :
    concatBytes (headerSlots.map (unpack π)) = frontHeader π := by
  rw [headerSlots,List.map_append,concatBytes_append,raw_eq _ _ _ (by omega)]
  unfold frontHeader
  rw [pushU64LE_eq,pushU64LE_eq]
  congr 1

def virtualPrefix (π front : Proof) :=
  front.extract 0 840 ++ π.extract 6224 6360 ++ front.extract 840 7256 ++ π.extract 6360 17232

theorem full_prefix (π front : Proof) (hp : 17232 ≤ π.size)
    (h : expand π = some front) (sz : front.size = 7256) :
    concatBytes (slots.map (unpack π)) = virtualPrefix π front := by
  let body := concatBytes ((bodySlots bodySpec 103 0).map (unpack π))
  have hs : (frontHeader π).size = 840 := by
    unfold frontHeader
    rw [ByteArray.size_append,show (pushU64LE (pushU64LE (ByteArray.mk Cert.magicB.toArray)
      1) 131072).size = 24 by decide]
    simp; omega
  have he : front = frontHeader π ++ body := expanded π front h
  have left : front.extract 0 840 = frontHeader π := by rw [he,← hs,ByteArray.extract_append]; simp
  have right : front.extract 840 7256 = body := by
    rw [← sz,he,← hs,ByteArray.size_append,show (frontHeader π).size = (frontHeader π).size+0 from rfl,Nat.add_assoc,ByteArray.extract_append_size_add]
    simp
  rw [slots,List.map_append,List.map_append,List.map_append,concatBytes_append,concatBytes_append,
    concatBytes_append,header_eq _ (by omega),raw_eq π 778 17 (by omega),raw_eq π 795 1359 (by omega),
    virtualPrefix,left,right]

end Packed674.Machine.Chain

import PackedAccepted

namespace Packed674.Front
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB Lvm6.Subfield32.Fast
set_option maxRecDepth 7000
set_option maxHeartbeats 450000

abbrev UnpackState := ByteArray × Nat × Nat

theorem loop_prefix {xs : Array (Nat × Nat)} {init last : UnpackState}
    {f : Nat × Nat → UnpackState → Option (ForInStep UnpackState)}
    (loop : forIn xs init f = some last)
    (step : ∀ a s z, f a s = some z → ∃ t b, z = .yield t ∧ t.1 = s.1 ++ b) :
    ∃ b, last.1 = init.1 ++ b := by
  rw [← Array.forIn_toList] at loop
  generalize xs.toList = ys at loop
  induction ys generalizing init with
  | nil =>
    rw [List.forIn_nil] at loop
    exact ⟨.empty,by cases loop; simp⟩
  | cons a ys ih =>
    rw [List.forIn_cons] at loop
    obtain ⟨z,hz,h⟩ := Option.bind_eq_some_iff.mp loop
    obtain ⟨t,b,rfl,hb⟩ := step a init z hz
    obtain ⟨d,hd⟩ := ih h
    exact ⟨b ++ d,by rw [hd,hb,ByteArray.append_assoc]⟩

def frontHeader (pi : Proof) : ByteArray :=
  pushU64LE (pushU64LE (ByteArray.mk Cert.magicB.toArray) 1) 131072 ++ pi.extract 8 824

theorem expand_prefix {pi front : Proof} (h : expand pi = some front) :
    packedSize ≤ pi.size ∧ ∃ b, front = frontHeader pi ++ b := by
  simp only [expand,bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,hg,_,_,v,loop,_,_,he⟩ := h
  change some v.1 = some front at he
  cases he
  constructor
  · unfold guard at hg
    split at hg
    · assumption
    · cases hg
  apply loop_prefix loop
  rintro ⟨tag,n⟩ ⟨out,off,bit⟩ z hz
  dsimp only at hz
  split at hz
  · cases hz
    exact ⟨_,_,rfl,rfl⟩
  · simp only [guard] at hz
    split at hz
    · cases hz
      exact ⟨_,_,rfl,pushU64LE_eq _ _⟩
    · cases hz

end Packed674.Front

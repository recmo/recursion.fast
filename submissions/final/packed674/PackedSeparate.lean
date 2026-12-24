import PackedFutureTotal
import PackedDrawQuota

namespace Packed674.Machine.Future
open RecursionFast Lvm Lvm.FS Lvm6.Balanced PackedTable Finset LeanVM.Parameters
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 6000

def Away : Future → Prop
  | .done _ => True
  | .ask q f => q ∉ keys ∧ ∀ a, Away (f a)

theorem key_length {q : ByteArray} (hq : q ∈ keys) : q.size = 16 := by
  obtain ⟨l,_,hl⟩ := mem_biUnion.mp hq
  obtain ⟨g,_,rfl⟩ := mem_image.mp hl
  exact DomainLog.length_request _ _

theorem digest_away (d : Digest) : digestBytes d ∉ keys := by
  intro h
  have e := key_length h
  rw [show (digestBytes d).size = 32 from d.size_toArray] at e
  exact (by decide : (32:Nat) ≠ 16) e

theorem more_away (l : Layer) (bad : List Nat → Prop) (n : Nat) (d : Digest) (ps : List Nat) :
    Away (more l bad n d ps) := by
  induction n generalizing d ps with
  | zero => rw [more,Away]; trivial
  | succ n ih =>
    rw [more,Away]
    exact ⟨digest_away d,fun a => ih _ _⟩

theorem test_away (l : Layer) (S : Finset Nat) (d : Digest) : Away (test l S d) := by
  unfold test draw
  split
  · exact more_away ..
  · rw [Away]; trivial

theorem pair_away (price : Nat) (bad : Finset (E2 × E2)) (a : Digest) :
    Away (pair price bad a) := by
  rw [pair,Away,ByteArray.append_empty]
  exact ⟨digest_away a,fun _ => by rw [Away]; trivial⟩

theorem advance_away (q : ByteArray) (a : Digest) {x : Future} (h : Away x) :
    Away (advance q a x) := by
  cases x with
  | done => exact h
  | ask k f =>
    rw [advance]
    split
    · rw [Away] at h; exact h.2 a
    · exact h

theorem track_away (p : Plan) (ok : ∀ L q a, Away (p.issue L q a)) (L : Log) :
    ∀ x ∈ track p L, Away x := by
  induction L using List.reverseRecOn with
  | nil => simp [track,List.reverseRecOn]
  | append_singleton L e ih =>
    obtain ⟨q,a⟩ := e
    rw [track_add]
    split
    · simp
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hm
    · exact ok ..
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
    exact advance_away _ _ (ih _ hy)

theorem separate_of_away (p : Plan) (ok : ∀ L q a, Away (p.issue L q a))
    (skip : ∀ L q a, q ∈ keys → p.issue L q a = .done false) : Separate p := by
  intro L q a hq
  have stay : (track p L).map (advance q a) = track p L := by
    refine (List.map_congr_left (f := advance q a) (g := id) (l := track p L) ?_).trans (List.map_id _)
    intro x hx
    have away := track_away p ok L x hx
    cases x with
    | done => rfl
    | ask k f =>
      rw [Away] at away
      rw [advance,ite_eq_right (show q ≠ k from fun e => away.1 (e ▸ hq))]
      rfl
  unfold capital
  rw [track_add]
  split
  · simp [totalRisk]
  · simp [stay,skip _ _ _ hq,totalRisk,risk]

end
end Packed674.Machine.Future

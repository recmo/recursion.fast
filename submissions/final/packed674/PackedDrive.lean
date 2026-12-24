import PackedFreeze

namespace Packed674.Front
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB
set_option maxRecDepth 10000
set_option maxHeartbeats 450000

variable {L : Log} (π : ByteArray)

def Tracks (L : Log) (f : NStep) : Prop :=
  ∀ s k, (f s k).runLog L = some true →
    ∃ t, (k t).runLog L = some true ∧ (Wire.Anchored L s.st → Wire.Anchored L t.st) ∧
      ∀ k' : NS → OProg Bool, (k' t).runLog L = some true → (f s k').runLog L = some true

theorem seq_tracks {f g : NStep} (hf : Tracks L f) (hg : Tracks L g) :
    Tracks L ((PN π []).seq f g) := by
  intro s k h
  obtain ⟨u,hu,ha,hr⟩ := hf s (fun t => g t k) h
  obtain ⟨v,hv,hb,hs⟩ := hg u k hu
  exact ⟨v,hv,hb ∘ ha,fun k' e => hr _ (hs k' e)⟩

theorem read_tracks (n : Nat) : Tracks L ((PN π []).rd n) := by
  intro s k h
  simp only [PN] at h ⊢
  split at h
  · cases h
  next ok => exact ⟨_,h,id,fun _ e => by rwa [ite_eq_right ok]⟩

theorem draw_tracks (test upd) : Tracks L ((PN π []).draw test upd) := by
  intro s k h
  simp only [PN] at h ⊢
  split at h
  next ok =>
    rw [OProg.runLog] at h
    cases he : L.find? (fun x => decide (x.1 = digestBytes s.st ++ s.buf)) with
    | none => simp [he] at h
    | some x =>
      have hm := List.mem_of_find?_eq_some he
      have eq := List.find?_some he
      simp at eq
      simp only [he,Option.bind_some] at h
      split at h
      next check =>
        refine ⟨_,h,fun a => ⟨x.1,eq.symm ▸ a.extend _,hm⟩,?_⟩
        intro k' e
        simp only [ite_eq_left ok,OProg.runLog,he,Option.bind_some,ite_eq_left check]
        exact e
      next => cases h
  next => cases h

theorem rep_tracks {f : NStep} (h : Tracks L f) : ∀ n, Tracks L ((PN π []).rep f n)
  | 0 => fun s _ e => ⟨s,e,id,fun _ a => a⟩
  | n+1 => seq_tracks π h (rep_tracks h n)

def simple : V.Item → Bool
  | .E _ | .K _ | .G _ | .D _ | .B => true
  | _ => false

theorem item_tracks (it : V.Item) (hi : simple it) : Tracks L ((PN π []).item [] it) := by
  cases it with
  | E k => exact rep_tracks π (read_tracks π 16) k
  | K k => exact rep_tracks π (read_tracks π 8) k
  | G g => exact seq_tracks π (read_tracks π 8) (draw_tracks π (pw g) keepPs)
  | D k => exact rep_tracks π (draw_tracks π tt keepPs) k
  | B => exact draw_tracks π tt keepPs
  | _ => cases hi

theorem walk_tracks : ∀ items, items.all simple → Tracks L (driveN π [] items)
  | [],_ => fun s _ e => ⟨s,e,id,fun _ a => a⟩
  | i::is,h => by
    rw [List.all_cons] at h
    obtain ⟨hi,hs⟩ := Bool.and_eq_true_iff.mp h
    exact seq_tracks π (item_tracks π i hi) (walk_tracks is hs)

theorem simple_schedule : schedule.all simple := by decide
end Packed674.Front

namespace Packed674.Front
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB
set_option maxRecDepth 10000
set_option maxHeartbeats 450000
variable {L : Log} {u : Wire.Cursor} {initial : Digest × Array Sample}

theorem finished {target : FE2} {dot : Dot7}
    (h : (finishFactored target dot u initial).runLog L = some true) :
    ∃ sizes eq t, Wire.Success L (Wire.opening target initial) u (sizes,eq) t ∧
      (projectWith dot eq == eq.required) = true := by
  unfold finishFactored at h
  obtain ⟨⟨o,t⟩,hp,hf⟩ := Wire.bind_inv h
  cases o with
  | none => cases hf
  | some v =>
    obtain ⟨sizes,eq⟩ := v
    exact ⟨sizes,eq,t,hp,Option.some.inj hf⟩

def startState (u : Wire.Cursor) : NS := ⟨840,u.pending,u.st,[],[],[],0⟩

theorem after_seed {front : ByteArray} (h : (afterSeed front u initial).runLog L = some true) :
    ∃ last : NS, ∃ target dot sizes eq t,
      (Wire.Anchored L u.st → Wire.Anchored L last.st) ∧
      (∀ k : NS → OProg Bool, (k last).runLog L = some true →
        (driveN front [] schedule (startState u) k).runLog L = some true) ∧
      last.off = front.size ∧ last.buf.isEmpty = true ∧
      frontClaim (hdrView P17B (Lvm6.Subfield32.Fast.hdrBytesB front)) front last.acc.reverse =
        some ((target,dot),[]) ∧
      Wire.Success L (Wire.opening target initial) {u with st := last.st,pending := last.buf}
        (sizes,eq) t ∧ (projectWith dot eq == eq.required) = true := by
  unfold afterSeed at h
  obtain ⟨last,hk,ha,hr⟩ := walk_tracks front schedule simple_schedule (startState u) _ h
  dsimp only at hk
  split at hk
  · cases hk
  next ok =>
    simp at ok
    split at hk
    next target dot claim =>
      obtain ⟨sizes,eq,t,hp,hf⟩ := finished hk
      exact ⟨last,target,dot,sizes,eq,t,ha,hr,ok.1,ok.2,claim,hp,hf⟩
    next => cases hk

end Packed674.Front

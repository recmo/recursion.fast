import PackedHistoryBack
import PackedDrive

namespace Packed674.Front
open Machine Lvm.FS
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB
set_option maxRecDepth 10000
set_option maxHeartbeats 450000

variable {L : Log} (π : ByteArray)

def Replays (L : Log) (f : NStep) : Prop :=
  ∀ s k, (f s k).runLog L = some true →
    ∃ t, (k t).runLog L = some true ∧
      ∀ R q, History L q R → ¬FullBad L → Seen R t.st →
        Seen R s.st ∧ ∀ k' : NS → OProg Bool, (f s k').runLog R = (k' t).runLog R

theorem seq_replays {f g : NStep} (hf : Replays L f) (hg : Replays L g) :
    Replays L ((PN π []).seq f g) := by
  intro s k h
  obtain ⟨u,hu,hr⟩ := hf s (fun t => g t k) h
  obtain ⟨v,hv,hs⟩ := hg u k hu
  refine ⟨v,hv,?_⟩
  intro R q hist clean seen
  obtain ⟨mid,b⟩ := hs R q hist clean seen
  obtain ⟨start,a⟩ := hr R q hist clean mid
  exact ⟨start,fun k' => (a (fun t => g t k')).trans (b k')⟩

theorem read_replays (n : Nat) : Replays L ((PN π []).rd n) := by
  intro s k h
  simp only [PN] at h ⊢
  split at h
  · cases h
  next ok => exact ⟨_,h,fun _ _ _ _ seen => ⟨seen,fun _ => by rw [ite_eq_right ok]⟩⟩

theorem draw_replays (test upd) : Replays L ((PN π []).draw test upd) := by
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
        refine ⟨_,h,?_⟩
        intro R q hist clean seen
        obtain ⟨r,d⟩ := x
        change r = _ at eq
        subst r
        obtain ⟨ha,hb⟩ := hist.back clean s.buf hm seen
        refine ⟨ha,fun k' => ?_⟩
        simp only [ite_eq_left ok,OProg.runLog,hb,Option.bind_some,ite_eq_left check]
      next => cases h
  next => cases h

theorem rep_replays {f : NStep} (h : Replays L f) : ∀ n, Replays L ((PN π []).rep f n)
  | 0 => fun s _ e => ⟨s,e,fun _ _ _ _ seen => ⟨seen,fun _ => rfl⟩⟩
  | n+1 => seq_replays π h (rep_replays h n)

theorem item_replays (it : V.Item) (hi : simple it) : Replays L ((PN π []).item [] it) := by
  cases it with
  | E k => exact rep_replays π (read_replays π 16) k
  | K k => exact rep_replays π (read_replays π 8) k
  | G g => exact seq_replays π (read_replays π 8) (draw_replays π (pw g) keepPs)
  | D k => exact rep_replays π (draw_replays π tt keepPs) k
  | B => exact draw_replays π tt keepPs
  | _ => cases hi

theorem walk_replays : ∀ items, items.all simple → Replays L (driveN π [] items)
  | [],_ => fun s _ e => ⟨s,e,fun _ _ _ _ seen => ⟨seen,fun _ => rfl⟩⟩
  | i::is,h => by
    rw [List.all_cons] at h
    obtain ⟨hi,hs⟩ := Bool.and_eq_true_iff.mp h
    exact seq_replays π (item_replays π i hi) (walk_replays is hs)


open scoped Classical
theorem drive_replay {R : Log} {q : ByteArray} (hist : History L q R) (clean : ¬FullBad L)
    {s last : NS} (seen : Seen R last.st)
    (drive : ∀ k : NS → OProg Bool, (k last).runLog L = some true →
      (driveN π [] schedule s k).runLog L = some true) :
    Seen R s.st ∧ ∀ k : NS → OProg Bool, (driveN π [] schedule s k).runLog R = (k last).runLog R := by
  let k := fun t : NS => OProg.ret (decide (t = last))
  obtain ⟨v,hv,hr⟩ := walk_replays π schedule simple_schedule s k (drive k (by simp [k,OProg.runLog]))
  simp [k,OProg.runLog] at hv
  subst v
  exact hr R q hist clean seen

end Packed674.Front

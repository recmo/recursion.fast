import PackedBEEPGridDispatch

namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Lvm6 Lvm6.Balanced Lvm6.V
open Machine
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

def pushRead (raw : ByteArray) (s : NS) (w : Nat) : NS :=
  {s with off := s.off+w,buf := s.buf ++ raw.extract s.off (s.off+w), acc := .rd s.off w :: s.acc,nr := s.nr+1}

def pushDraw (s : NS) (d : Digest) : NS :=
  {s with st := d,buf := .empty,acc := .draw d :: s.acc}

def query (s : NS) := digestBytes s.st ++ s.buf

inductive Trace (L : Log) (raw : ByteArray) : NS → NS → List Nat → Prop
  | nil {s} : Trace L raw s s []
  | rd {s z w ws} (nz : w ≠ 0) (bound : s.off+w ≤ raw.size)
      (next : Trace L raw (pushRead raw s w) z ws) : Trace L raw s z (w::ws)
  | draw {s z d ws} (cap : (query s).size ≤ queryCap) (mem : (query s,d) ∈ L)
      (next : Trace L raw (pushDraw s d) z ws) : Trace L raw s z (0::ws)

variable {L : Log} {raw : ByteArray} {s t z : NS} {ws vs : List Nat}

theorem Trace.append (h : Trace L raw s t ws) (g : Trace L raw t z vs) :
    Trace L raw s z (ws ++ vs) := by
  induction h with
  | nil => exact g
  | rd nz bound _ ih => exact .rd nz bound (ih g)
  | draw cap mem _ ih => exact .draw cap mem (ih g)

def Runs (L : Log) (raw : ByteArray) (f : NStep) (ws : List Nat) :=
  ∀ s k, (f s k).runLog L = some true → ∃ t, (k t).runLog L = some true ∧ Trace L raw s t ws

theorem seq_runs {f g : NStep} (a : Runs L raw f ws) (b : Runs L raw g vs) :
    Runs L raw ((PN raw []).seq f g) (ws ++ vs) := by
  intro s k h
  obtain ⟨t,ht,st⟩ := a s (fun t => g t k) h
  obtain ⟨z,hz,tz⟩ := b t k ht
  exact ⟨z,hz,st.append tz⟩

theorem rep_runs {f : NStep} {w : Nat} (a : Runs L raw f [w]) :
    ∀ n, Runs L raw ((PN raw []).rep f n) (List.replicate n w)
  | 0 => fun s _ h => ⟨s,h,.nil⟩
  | n+1 => by rw [List.replicate_succ]; exact seq_runs a (rep_runs a n)

theorem read_runs (w : Nat) (nz : w ≠ 0) : Runs L raw ((PN raw []).rd w) [w] := by
  intro s k h
  simp only [PN] at h
  split at h
  · cases h
  next ok => exact ⟨_,h,.rd nz (by omega) .nil⟩

theorem draw_runs (test) : Runs L raw ((PN raw []).draw test keepPs) [0] := by
  intro s k h
  simp only [PN] at h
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
        refine ⟨_,h,.draw ?_ ?_ .nil⟩
        · rw [query,ByteArray.size_append,show (digestBytes s.st).size = 32 from s.st.size_toArray]; exact ok
        · rwa [query,← eq,Prod.mk.eta]
      next => cases h
  next => cases h

theorem item_runs (it : V.Item) (hi : Front.simple it) :
    Runs L raw ((PN raw []).item [] it) (atoms it) := by
  cases it with
  | E k => exact rep_runs (read_runs 16 (by decide)) k
  | K k => exact rep_runs (read_runs 8 (by decide)) k
  | G g => exact seq_runs (read_runs 8 (by decide)) (draw_runs (pw g))
  | D k => exact rep_runs (draw_runs tt) k
  | B => exact draw_runs tt
  | _ => cases hi

theorem walk_runs : ∀ items, items.all Front.simple → Runs L raw (driveN raw [] items) (items.flatMap atoms)
  | [],_ => fun s _ e => ⟨s,e,.nil⟩
  | i::is,h => by
    rw [List.all_cons] at h
    obtain ⟨hi,hs⟩ := Bool.and_eq_true_iff.mp h
    exact seq_runs (item_runs i hi) (walk_runs is hs)

end Packed674.BEEP.Grid

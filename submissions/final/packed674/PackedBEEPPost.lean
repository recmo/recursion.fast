import PackedBEEPFeed

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.Balanced Adaptive
open Machine Machine.Future Wire Adaptive.DensePruning LeanVM.Parameters
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 7000

variable {n : Nat} {q p : ByteArray} {L t : Log} {x : Draw n}

theorem prior_history (h : History L p (trail q t x)) (ne : t ≠ []) (pos : 0 < n) :
    History L q t := by
  induction n generalizing q t p with
  | zero => omega
  | succ n ih =>
    rw [trail] at h
    have hist : ∃ z, History L z ((q,x 0)::t) := by
      cases n with
      | zero => rw [trail] at h; exact ⟨_,h⟩
      | succ n => exact ⟨_,ih h (by simp) (by omega)⟩
    obtain ⟨z,hz⟩ := hist
    cases hz with
    | start => contradiction
    | next prev _ _ => exact prev

theorem history_nonempty (h : History L q t) : t ≠ [] := by cases h <;> simp

variable {k : Fin 3} (z : Position k → Word) (f : Feed z 4)

def roundStart : Fin 4 → Nat := ![0,6,11,15]

def Posts (g : Dispatch) (start : Nat) : Prop :=
  ∀ (i : Fin 4) pre q t, t.length = start + roundStart i →
    g pre q t = foldTest z f i pre q t

def Reads {m : Nat} (a : Feed z m) (q : ByteArray) (t : Log) (s : LayerState z m)
    (cs : List Packed674.Sample) (L : Log) : Prop :=
  ∀ pre tail, L = pre ++ tail → History pre q t → a pre q t = (s,cs)

theorem Reads.nextRound {m j n : Nat} {a : Feed z (m+1)} {s : LayerState z (m+1)}
    {r : Round (n+2)} {u v : Cursor} {ss : Array Packed674.Sample}
    (h : Reads z a r.segment.query t s r.data.cs L) (layout : r.Layout L j u v ss)
    (ne : t ≠ []) {q : ByteArray} (b : pending (j+1) q = v.pending) :
    Reads z (advanceFeed z j n a) q (trail r.segment.query t r.segment.draw)
      (next z j s r) (r.out ++ [r.fresh v.pending]) L := by
  intro pre tail eq hist
  exact advanceFeed_eq z layout (h _ _ eq (prior_history hist ne (by omega))) b

end
end Packed674.BEEP

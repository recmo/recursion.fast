import UnifiedFinishSem

namespace Packed674.Unified.Emit
open RecursionFast Lvm Lvm.T Lvm6
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

attribute [local irreducible] packet lengths parse replay

theorem packet_lengths (q : Stack) : (packet q).tr.map (fun e => e.1.size) = lengths := by
  unfold packet
  exact trace_sizes_of_words (lane q)

private theorem member_le_max {x : Nat} {xs : List Nat} (h : x ∈ xs) (a : Nat) :
    x ≤ xs.foldl max a := by
  have init (b : Nat) (ys : List Nat) : b ≤ ys.foldl max b := by
    induction ys generalizing b with
    | nil => exact le_rfl
    | cons y ys ih => exact le_trans (le_max_left _ _) (ih _)
  induction xs generalizing a with
  | nil => cases h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | m
    · exact le_trans (le_max_right _ _) (init _ _)
    · exact ih m _

theorem packet_bounds (q : Stack) :
    (packet q).tr.length = 1585 ∧ ∀ e ∈ (packet q).tr, e.1.size ≤ 8304 := by
  have h := packet_lengths q
  refine ⟨by simpa only [List.length_map] using
    (congrArg List.length h).trans lengths_checked.2.1,?_⟩
  intro e he
  have hx : e.1.size ∈ lengths := h ▸ List.mem_map_of_mem (f := fun z => z.1.size) he
  exact (member_le_max hx 0).trans_eq lengths_checked.2.2

/-- All resource checks follow from the fixed trace layout and replay.
    The circuit only has to establish the authenticated statement and run. -/
theorem checked_of_replay {vk c : Digest} {q : Stack} {h : Header}
    (key : h.vk = vk) (statement : c = nodeStmt h.A h.B) (read : parse (packet q).π = some h)
    (signed : SigOk vk (traceDigest (packet q).tr) (packet q).σ = true)
    (run : (replay decision h).runSeq (packet q).tr = some true) : Checked vk c q h := by
  have valid : validHeader h = true := by
    cases hv : validHeader h
    · simp [replay,hv] at run
      cases ht : (packet q).tr <;> simp [ht,OProg.runSeq] at run
    · rfl
  simp only [validHeader,Bool.and_eq_true,decide_eq_true_eq] at valid
  have wire : h.wire = (packet q).π := by
    unfold parse at read
    split_ifs at read
    cases Option.some.inj read
    rfl
  have sz := valid.1.1.1
  rw [wire] at sz
  obtain ⟨n,cap⟩ := packet_bounds q
  exact ⟨key,statement,read,by rw [sz]; decide,by rw [n]; decide,
    fun e he => (cap e he).trans (by decide),signed,run⟩

end Packed674.Unified.Emit

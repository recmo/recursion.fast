import PackedExtScatter

namespace Packed674.Machine.Transfer
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8000

variable (b : Layout)

theorem mono (h : Fits b) : StrictMono (address b) :=
  fun _ _ e => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left e h.pos) _

theorem step (h : Fits b) (I : Array Word) (M : Mem) (hz : XB.mem6B ≤ M.size)
    (j : Nat) (s : St) (hj : j < b.count) (m : Moving b M j s) :
    Moving b M (j+1) (decS 196 (semXIR I (body b) s)) := by
  let a := semXIR I (fetch b) s
  let d := semXIR I (.store 200 198) a
  let t := decS 196 (semXIR I (advance b) d)
  have so : origin b j ≤ origin b b.count :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ hj.le) _
  have sl : b.src ≤ origin b j := Nat.le_add_right _ _
  have low (i : Nat) : regs ≤ address b i := h.low.trans (Nat.le_add_right _ _)
  have hi := (mono b h hj).trans_le h.apart
  have limit := h.high
  have hh : XB.mem6B < 2^64 := by decide
  obtain ⟨ea,fa,ia⟩ := fetch_sem b I s m.inv j m.src (by omega)
  have size : a.M.size = M.size := (size_sem I (fetch b) s).trans m.size
  obtain ⟨eb,fb,ib⟩ := store_sem I a ia (v := 198) (by decide) (by decide)
    ((fa 200 (by decide)).trans m.dst) (low j) (by omega) (by omega)
  have orig : value b s.M j = value b M j := by
    unfold value
    rw [m.keep _ (by have := low j; omega) (fun i hi' => by have := mono b h hi'; omega)]
  have l := low j
  unfold regs at l
  obtain ⟨ic,ec,ed,fc⟩ := advance_sem b I d ib j
    ((fb 199 (by omega) (by decide)).trans ((fa 199 (by decide)).trans m.src))
    ((fb 200 (by omega) (by decide)).trans ((fa 200 (by decide)).trans m.dst))
  have keep (z : Nat) (hr : regs ≤ z) : rd t.M z = rd d.M z := by
    exact (rd_decS (by unfold regs at hr; omega) _).trans (fc z hr)
  have same (z : Nat) (hr : regs ≤ z) (ne : z ≠ address b j) : rd t.M z = rd s.M z := by
    refine (keep z hr).trans ?_
    unfold regs at hr
    exact (fb z ne (by unfold cTmp; omega)).trans (fa z (by omega))
  rw [body,semXIR_seq,semXIR_seq]
  refine ⟨inv_decS ic (by decide),?_,?_,?_,?_,?_⟩
  · simp only [size_decS,size_sem,m.size]
  · rw [rd_decS (by decide),ec]
  · rw [rd_decS (by decide),ed]
  · intro i hi'
    by_cases eq : i = j
    · subst i; exact (keep _ (low j)).trans (eb.trans (ea.trans orig))
    · exact (same _ (low i) ((mono b h).injective.ne eq)).trans (m.written i (by omega))
  · intro z hr ho
    exact (same _ hr (ho j (by omega))).trans (m.keep z hr fun i hi' => ho i (by omega))

theorem copy_sem (h : Fits b) (I : Array Word) (s : St) (hs : X.Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) :
    let t := semXIR I (copy b) s
    X.Inv t.M ∧ (∀ j < b.count, rd t.M (address b j) = value b s.M j) ∧
    ∀ z, regs ≤ z → (∀ j < b.count, z ≠ address b j) → rd t.M z = rd s.M z := by
  have limit : b.count < 2^64 := by
    have := h.high
    have := h.apart
    have e := Nat.le_mul_of_pos_left b.count h.pos
    unfold address origin at *
    have := (by decide : XB.mem6B < 2^64)
    omega
  obtain ⟨ht,hn,h0⟩ := start_sem b I s hs
  have he := loopK_run I (c := 196) (n := 197) (body b) (Moving b s.M)
    _ ht (by decide) (by decide) (by decide) hn limit h0 (step b h I s.M hz)
  exact ⟨he.inv,he.written,he.keep⟩

end Packed674.Machine.Transfer

import PublicOutside76Support
namespace Packed674.Columns14.PublicOutside
open RecursionFast Lvm.FS Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Machine Machine.Cascade
set_option autoImplicit false
variable (v : Proof)
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open PublicChain
variable {L : Log} {pi : Proof} {c : Digest}

theorem replay_eq (n : Nat) (hn : n < 277) :
    fmAns (PublicChain.target (v)) zeroDL (short v L c pi) n =
      fmAns (PublicChain.target (v)) zeroDL L n := by
  let T := PublicChain.target (v)
  have size (i : Nat) (s : Digest) : (T i s).size ≤ 2^20 := by
    unfold T PublicChain.target
    split
    · decide
    · obtain ⟨_,_,cap⟩ := span_valid i
      rw [ByteArray.size_append,show (digestBytes s).size = 32 from s.size_toArray,
        Machine.Chain.piece, ByteArray.size_extract]
      omega
  have retain (i : Nat) (hi : i < 277) (e : ByteArray × Digest) (sz : e.1.size ≤ 2^20)
      (ans : fmAns T zeroDL L i = some e.2) : keep (support v L c pi) e = true := by
    refine decide_eq_true ⟨List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ ?_)),sz⟩
    apply List.mem_append_right
    exact List.mem_filterMap.mpr ⟨i,List.mem_range.mpr hi,ans⟩
  induction n with
  | zero =>
    rw [fmAns,fmAns]
    apply congrArg (Option.map Prod.snd)
    apply filtered_find
    intro e he
    have eq := List.find?_some he
    simp only [decide_eq_true_eq] at eq
    exact retain 0 hn e (by rw [eq]; exact size ..) (by rw [fmAns,he]; rfl)
  | succ n ih =>
    rw [fmAns,fmAns,ih (by omega)]
    cases a : fmAns (PublicChain.target (v)) zeroDL L n with
    | none => rfl
    | some s =>
      simp only [Option.bind]
      apply congrArg (Option.map Prod.snd)
      apply filtered_find
      intro e he
      have eq := List.find?_some he
      simp only [decide_eq_true_eq] at eq
      refine retain _ hn e (by rw [eq]; exact size ..) ?_
      unfold T
      rw [fmAns,a]
      simp only [Option.bind,he,Option.map_some]

theorem captured (k : Fin 3) (cs : Array (FE2 × FE2))
    (h : Captured L v k cs) : Captured (short v L c pi) v k cs := by
  refine ⟨h.1,fun j => ?_⟩
  obtain ⟨a,b,ha,hb,ea,eb⟩ := h.2 j
  have d : shiftAt k j.val ≤ 15 := by unfold shiftAt; split; decide; unfold Machine.Chain.delta; split <;> decide
  have top : startAt k ≤ 260 := by fin_cases k <;> decide
  have bound : atPair k j.val + 1 < 277 := by unfold atPair; omega
  exact ⟨a,b,(replay_eq v (atPair k j.val) (by omega)).trans ha,(replay_eq v (atPair k j.val+1) bound).trans hb,ea,eb⟩

end Packed674.Columns14.PublicOutside

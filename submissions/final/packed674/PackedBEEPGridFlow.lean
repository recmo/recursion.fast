import PackedBEEPGridSafe

namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS Lvm.Replay LeanVM.Parameters Lvm6 Lvm6.Balanced Lvm6.V Finset
open Machine Machine.Future
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front
open scoped NNReal ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
noncomputable section

variable {α : Type} {P : VerifierProgram α} {pre : List Ev → Prop}
    {post : α → List Ev → Prop} (S : Spec P pre post Params17BS.εIB_enn 0 0)
    {f : Dispatch} {L t : Log} {gs : List Group}
    {h : List Ev} {s z : NS} {rs ws : List Nat} {n : Nat} {q bs raw : ByteArray}

theorem flow (clean : ¬FullBad L) (live : (book (Machine.schedule (demands f)) L).failed = false)
    (tr : Trace L raw s z (gs.flatMap code)) (well : gs.all (fun g => !g.1.isEmpty && g.1.all (· != 0)))
    (aligned : gs.all (fun g => decide (g.1.sum % 8 = 0))) (pending : s.buf.size % 8 = 0)
    (fixed : Fixed f (sampleTest S) L t gs (evs raw s) s)
    (prior : Prior L s.st t) (reach : P.Reach initial (evs raw s))
    (safe : S.V initial (evs raw s) ≠ 1) (valid : P.after (evs raw z) ≠ none) :
    S.V initial (evs raw z) ≠ 1 := by
  induction gs generalizing s t with
  | nil =>
    rw [List.flatMap_nil] at tr
    cases tr
    exact safe
  | cons g gs ih =>
    obtain ⟨rs,n⟩ := g
    simp only [List.all_cons,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff] at well
    rw [List.flatMap_cons,code,List.append_assoc] at tr
    obtain ⟨a,readsTr,cont⟩ := tr.split
    obtain ⟨b,drawsTr,rest⟩ := cont.split
    obtain ⟨bs,st,buf,eq⟩ := readsTr.chunks well.1.2
    have qa : query a = digestBytes s.st ++ (s.buf ++ bs) := by rw [query,st,buf]
    obtain ⟨x,tail,hist,seen,len,val,ev,empty,past⟩ := drawsTr.spell (st.symm ▸ prior)
    obtain ⟨suffix,finish⟩ := rest.evs_prefix
    rw [finish] at valid
    have defB := phase_defined valid
    rw [ev,eq] at defB
    obtain ⟨hr,small⟩ := read_bound S reach safe well.1.1 (phase_defined defB)
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at aligned
    have size : (query a).size ≠ 69 ∧ (query a).size ≠ 261 := by
      rw [query,ByteArray.size_append,show (digestBytes a.st).size = 32 from a.st.size_toArray,
        readsTr.sum_read well.1.2]
      have ha : rs.sum % 8 = 0 := aligned.1
      have zero : (32+(s.buf.size + rs.sum)) % 8 = 0 := by
        rw [Nat.add_mod, Nat.add_mod s.buf.size, pending, ha]
      constructor <;> intro he <;> rw [he] at zero <;> contradiction
    have safeB := protected_draw S clean live fixed size qa hist seen hr small defB
    refine ih rest well.2 aligned.2 (by rw [empty]; decide) ?_ past ?_ ?_
    · rw [ev,eq]
      exact fixed.later qa len val empty
    · rw [ev,eq]
      exact samples_reachable _ (List.ofFn (chalOf ∘ x)) hr defB
    · rwa [ev,eq]

end
end Packed674.BEEP.Grid

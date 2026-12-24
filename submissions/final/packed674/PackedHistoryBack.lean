import PackedHistoryPrefix

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.Bip Lvm6 Lvm6.V Lvm6.UnifiedPot
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

variable {L t : Log} {q : ByteArray} {a s : Digest}

def Seen (t : Log) (a : Digest) := ∃ q, (q,a) ∈ t

theorem History.sub (h : History L q t) : ∀ e ∈ t, e ∈ L := by
  induction h with
  | start mem _ _ => simpa
  | next _ mem _ ih => exact List.forall_mem_cons.mpr ⟨mem,ih⟩

theorem History.parent (h : History L q t) (b : ByteArray)
    (e : (digestBytes s ++ b,a) ∈ t) : Seen t s := by
  induction h with
  | start mem ver cap =>
    have eq := congrArg (fun z : ByteArray × Digest => z.1.size) (List.mem_singleton.mp e)
    have size : (digestBytes s).size = 32 := s.size_toArray
    change (digestBytes s ++ b).size = q0Q.size at eq
    rw [ByteArray.size_append,size,show q0Q.size = 7 by decide] at eq
    omega
  | next past mem cap ih =>
    rcases List.mem_cons.mp e with he|he
    · have eq := congrArg Prod.fst he
      cases past with
      | start hm _ _ =>
        have same := (previous_eq eq).1
        subst s
        exact ⟨_,List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩
      | next _ hm _ =>
        have same := (previous_eq eq).1
        subst s
        exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self⟩
    · obtain ⟨p,hp⟩ := ih he
      exact ⟨p,List.mem_cons_of_mem _ hp⟩

theorem History.back (h : History L q t) (clean : ¬FullBad L) (b : ByteArray)
    (mem : (digestBytes s ++ b,a) ∈ L) (seen : Seen t a) :
    Seen t s ∧ (t.find? (fun x => decide (x.1 = digestBytes s ++ b))) =
      some (digestBytes s ++ b,a) := by
  obtain ⟨r,hr⟩ := seen
  have nd : (L.map Prod.snd).Nodup := Classical.byContradiction fun e => clean (.inr (.inl e))
  have same := List.inj_on_of_nodup_map nd (h.sub _ hr) mem rfl
  rw [same] at hr
  refine ⟨h.parent b hr,?_⟩
  have unique : (L.map Prod.fst).Nodup := Classical.byContradiction fun e => clean (.inl e)
  cases eq : t.find? (fun x => decide (x.1 = digestBytes s ++ b)) with
  | none => exact False.elim (by simpa using List.find?_eq_none.mp eq _ hr)
  | some z =>
    have hv := List.find?_some eq
    simp only [decide_eq_true_eq] at hv
    exact congrArg some (List.inj_on_of_nodup_map unique (h.sub _ (List.mem_of_find?_eq_some eq)) mem hv)

end Packed674.Machine

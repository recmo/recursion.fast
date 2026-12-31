import PublicOutside76Support
import ExtractOpening76Suffix

namespace Packed674.Columns14.PublicOutside
open RecursionFast Lvm Lvm.FS Lvm6 Lvm6.Inner4Ary
open _root_.Trial.Entry
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
set_option exponentiation.threshold 1024

variable {L : Log} {D : List Digest}

theorem first_kept {q : ByteArray} {d : Digest} (h : firstAnswer L q = some d)
    (len : q.size ≤ 2^20) (mem : d ∈ D) :
    firstAnswer (L.filter (keep D)) q = some d := by
  unfold firstAnswer at h ⊢
  refine Eq.trans (congrArg (Option.map Prod.snd) (filtered_find ?_)) h
  intro e he
  have eq := List.find?_some he
  simp only [decide_eq_true_eq] at eq
  rw [he,Option.map_some,Option.some.injEq] at h
  exact decide_eq_true ⟨h.symm ▸ mem,by rw [eq]; exact len⟩

theorem follow_kept (n x : Nat) (sub : traceD L n x ⊆ D) :
    follow (L.filter (keep D)) n x = follow L n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [follow,follow]
    have len : (_root_.Trial.bytes 32 x).size ≤ 2^20 := by
      rw [PublicPrefix.bytes_size]; decide
    cases h : firstAnswer L (_root_.Trial.bytes 32 x) with
    | none =>
      have same : firstAnswer (L.filter (keep D)) (_root_.Trial.bytes 32 x) = none := by
        unfold firstAnswer at h ⊢
        rw [filtered_find]
        · exact h
        · intro e he; rw [he] at h; contradiction
      rw [same]
      rfl
    | some d =>
      rw [traceD,h] at sub
      rw [first_kept h len (sub (List.mem_cons_self ..))]
      simp only [bind,Option.bind_some,ih _ (fun _ hx => sub (List.mem_cons_of_mem _ hx))]

theorem prior (v : Proof) {c : Digest} {pi : Proof} {p : PrefixData}
    (h : recoverPrefix true c pi L = some p) :
    recoverPrefix true c pi (short v L c pi) = some p := by
  let w := pi.extract (pi.size-59) pi.size
  let u := _root_.Trial.unpack 20 20 (_root_.Trial.number w)
  have sub : traceInit L c pi ⊆ support v L c pi := fun _ hx =>
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hx)))
  unfold traceInit at sub
  dsimp only at sub
  rw [h] at sub
  have a := follow_kept (L := L) 6 u.1
    (fun _ hx => sub (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))))
  have b := follow_kept (L := L) 3 u.2
    (fun _ hx => sub (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))))
  unfold recoverPrefix at h ⊢
  simp only [bind,Option.bind_eq_some_iff,guard,Option.pure_def] at h
  obtain ⟨_,hg,x,hx,y,hy,d,hd,st,hs,hp⟩ := h
  have hw : w.size = 59 := by split at hg <;> first | contradiction | exact ‹_ ∧ _›.1
  cases hp
  have hd' := first_kept hd (by decide)
    (sub (List.mem_append_left _ (List.mem_append_right _ (by rw [hd]; simp))))
  have hs' := first_kept hs (by rw [boundSeed_size _ _ _ _ hw]; decide)
    (sub (List.mem_append_right _ (by simp)))
  simp only [bind,Option.bind_eq_some_iff,guard,Option.pure_def]
  exact ⟨_,hg,x,a.trans hx,y,b.trans hy,d,hd',st,hs',rfl⟩

end Packed674.Columns14.PublicOutside

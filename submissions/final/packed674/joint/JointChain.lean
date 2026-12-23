import JointFront

namespace Packed674.JointInner.Front
open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm6 Lvm6.X Lvm6.Whir Lvm6.Inner4Ary
open Lvm6.Inner4Ary.XSpec Lvm6.Inner4Ary.XFront
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000

def length (right : Bool) : Nat := if right then pzLeaf4 else pzPure4

def component (right : Bool) (π : Proof) :=
  π.extract (8 * shift right) (8 * shift right + length right)

def fs (right : Bool) (π : Proof) (p : Nat) (a : Digest) :=
  if p = 0 then Lvm.FS.toQ V.q06
  else Lvm.digestBytes a ++ π.extract (message right p).1 ((message right p).1 + (message right p).2)

theorem fits (right : Bool) : 8 * shift right + length right ≤ 225256 := by
  cases right <;> decide

theorem ok (right : Bool) : (original right).all (msgOk4 (length right)) = true := by
  cases right
  · exact chainOKPure4.1
  · exact chainOKLeaf4.1

theorem messages_ok (right : Bool) : (messages right).all (msgOk4 225256) = true := by
  apply List.all_eq_true.mpr
  intro m hm
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
  have good := List.all_eq_true.mp (ok right) e he
  have bound := fits right
  simp only [relocate, msgOk4, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at good ⊢
  exact ⟨⟨⟨by rw [Nat.add_mod, Nat.mul_mod_right]; simp [good.1.1.1], good.1.1.2⟩, by exact decide_eq_true (by omega)⟩, decide_eq_true good.2⟩

private theorem subpacket (b : ByteArray) (a c d e : Nat) (h : c + e ≤ d - a) (_h2 : d ≤ b.size) :
    (b.extract a d).extract c (c + e) = b.extract (a + c) (a + c + e) := by
  apply ByteArray.ext
  apply Array.ext'
  simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  rw [List.drop_take, List.take_take]
  have hm : min (c + e - c) (d - a - c) = e := by omega
  rw [hm, List.drop_drop]
  have ha : a + c + e - (a + c) = e := by omega
  rw [ha]

theorem fs_eq (right : Bool) (π : Proof) (hs : π.size = 225256) :
    fs right π = (if right then fsQLeaf4 else fsQPure4) (component right π) := by
  funext p a
  let m := (original right).getD (p - 1) (0, 0)
  have reduced : (if right then fsQLeaf4 else fsQPure4) (component right π) p a =
      if p = 0 then Lvm.FS.toQ V.q06 else
        Lvm.digestBytes a ++ (component right π).extract m.1 (m.1 + m.2) := by
    cases right <;> rfl
  rw [reduced, fs]
  split
  · rfl
  by_cases h : p - 1 < (original right).length
  · have eq : message right p = relocate right m := by
      simp only [message, messages, m, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem h, Option.map_some, Option.getD_some]
    have good : msgOk4 (length right) m = true := by
      unfold m
      rw [List.getD_eq_getElem _ _ h]
      exact List.all_eq_true.mp (ok right) _ (List.getElem_mem h)
    simp only [msgOk4, Bool.and_eq_true, decide_eq_true_eq] at good
    have bound := fits right
    rw [eq, component, subpacket _ _ _ _ _ (by omega) (by omega)]
    rfl
  · have hm : m = (0,0) := by simp [m, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : (original right).length ≤ p-1)]
    have he : message right p = (0,0) := by
      have n : (messages right).length ≤ p - 1 := by simp [messages]; omega
      simp [message, List.getD_eq_getElem?_getD, List.getElem?_eq_none n]
    simp [he, hm]

theorem scan (right : Bool) (c : Digest) (π : Proof) (L : Log) (hs : π.size = 225256)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (nh : ¬ StateHit L)
    (s : St) (hM : Inv s.M) (hsz : chEnd ≤ s.M.size) :
    let s' := semXIR (extractorInput c π L).toArray (chainIR logWord (count right) (table right) sd6) s
    ∀ p < count right, ∀ d,
      fmAns ((if right then fsQLeaf4 else fsQPure4) (component right π)) zeroDL L p = some d →
      ∀ m < 4, rd s'.M (ansB + 4 * p + m) = (packBytes d.toList).getD m 0 := by
  have n : count right = (messages right).length + 1 := by
    simp only [messages, List.length_map]; cases right <;> rfl
  have lim : count right ≤ 1024 := by
    unfold count; rw [chainOKLeaf4.2.1, chainOKPure4.2.1]; split <;> decide
  rw [← fs_eq right π hs]
  exact (chain4_sem_gen (msg := message right) (fsQ := fs right) (pL := logWord)
    (by rfl) n lim (by decide) (fun _ => rfl) (fun _ _ _ => rfl) (messages_ok right)
    c π L hs hq ht nh s hM hsz).1

end Packed674.JointInner.Front

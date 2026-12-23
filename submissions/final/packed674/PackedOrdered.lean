import PackedPayment
import Batteries.Tactic.OpenPrivate
open private Lvm6.Inner4Ary.Whir4Ext.win_digestBytes_append from Lvm6Inner4Whir4Ext

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.X Lvm6 Lvm6.CompactB Lvm6.CombinedCert LeanVM.Parameters Finset
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 5000

theorem answer_later {L tail : Log} {q : ByteArray} {a b : Digest}
    (clean : ¬FullBad ((L ++ [(q,a)]) ++ tail))
    (seen : (digestBytes a ++ ByteArray.empty,b) ∈ (L ++ [(q,a)]) ++ tail) :
    (digestBytes a ++ ByteArray.empty,b) ∈ tail := by
  rcases List.mem_append.mp seen with h | h
  · exfalso
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h
    apply clean
    right; right
    have le : i ≤ L.length := by simpa using hi
    refine ⟨i,L.length,le,by simp,?_⟩
    rw [List.getElem_append_left (by simp : L.length < (L ++ [(q,a)]).length),
      List.getElem_append_left hi,e,List.getElem_append_right le_rfl]
    simp only [Nat.sub_self,List.getElem_cons_zero]
    have sz : (digestBytes a ++ ByteArray.empty).size = 32 := by
      rw [ByteArray.append_empty]; exact a.size_toArray
    exact ⟨by rw [sz]; decide,0,mem_refOffsets_zero _,by rw [sz],
      (Lvm6.Inner4Ary.Whir4Ext.win_digestBytes_append _ _).symm⟩
  · exact h

attribute [local irreducible] Wire.fieldOf account
theorem live_pair {policy : Policy} {L : Log} {price : Nat} {ab : FE2 × FE2}
    (clean : ¬FullBad L) (live : (account policy L).failed = false)
    (logged : Wire.LoggedPair L price ab) :
    ∃ pre q a tail b, L = (pre ++ [(q,a)]) ++ tail ∧ Chain L q ∧
      (digestBytes a ++ ByteArray.empty,b) ∈ tail ∧ Wire.ticket a < Wire.fee price ∧
      Wire.fieldOf a = ab.1.toE2 ∧ Wire.fieldOf b = ab.2.toE2 ∧
      ∀ (chain : Chain pre q) (bad : Finset (E2 × E2)) (bound : bad.card ≤ price*2^128),
        policy pre q = Action.pair chain price bad bound → (ab.1.toE2,ab.2.toE2) ∉ bad := by
  obtain ⟨q,a,b,hq,ha,hb,paid,e,f⟩ := logged
  obtain ⟨pre,tail,eq⟩ := List.append_of_mem ha
  rw [show (q,a)::tail = [(q,a)] ++ tail from rfl,← List.append_assoc] at eq
  subst L
  have seen := answer_later clean hb
  refine ⟨pre,q,a,tail,b,rfl,hq,seen,paid,e,f,?_⟩
  intro chain bad bound issue
  have ne : pre ≠ [] := by
    rintro rfl
    cases chain with
    | start h _ => simp at h
    | next _ h _ => simp at h
  rw [← e,← f]
  exact pair_safe ne live (Classical.byContradiction fun e => clean (.inl e)) issue paid seen

theorem certificate_of_policy (setup : Fin 3 → XIR) (finish : XIR)
    (hs : ∀ i, SafeStage (setup i)) (ho : ∀ i, hasOut (setup i) = false)
    (hf : SafeStage finish) (hout : ∀ t, outs finish t ≤ outCap)
    (hz : sizeIR (setup 0) + sizeIR (setup 1) + sizeIR (setup 2) + sizeIR finish ≤ 622408)
    (hc : ∀ t, cost (setup 0) t + cost (setup 1) t + cost (setup 2) t +
      cost finish t ≤ 250000000000000 + 309*t)
    (policy : Digest → Policy)
    (recover : ∀ vk, Recovers (indexed (ingest setup) finish) (account (policy vk)) vk) :
    CertificateR XB.declared6B (candidate (indexed (ingest setup) finish)) :=
  certificate_of_ledger setup finish hs ho hf hout hz hc (fun vk => account (policy vk))
    (fun vk => accounted (policy vk)) recover

end
end Packed674.Machine

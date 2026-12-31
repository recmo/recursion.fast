import OpeningTrace76Binding
import OpeningTrace76Verified

-- Close the exceptional-site and frozen-path obligations using the
-- recovered bank, and account for the draw's excess in the same bank.
namespace Trial.Entry.Opening.Trace.Auth
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674 Machine Packed674.Layer Packed674.Wire Opening76Bank Opening76Ledger
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

def test (l : Layer) (pre : Log) (S : Finset Nat) :=
  Draw.priced l (truncHitWeight l.idx pre) (S ∪ exceptions l pre)

theorem test_excess (l : Layer) (pre : Log) (S : Finset Nat) :
    (test l pre S).excess ≤ logExcess pre := by
  rw [test,Draw.priced_excess]
  refine le_trans (le_of_eq ?_) (treeExcess_le_logExcess (t := l.idx) (by cases l <;> decide) pre)
  unfold Draw.charge Draw.multiplier treeExcess bankMult
  rw [show Draw.allowance l = baseAllow l.idx by cases l <;> decide,
      show queries l = drawsOf l.idx by cases l <;> decide]
  rfl

variable {l : Layer} {L pre tail : Log} {root : Digest} {cs : Pairs} {poly : Array FE2}
    {x : Fin (sites l) → Word} {P : E2[X]} {c t : Cursor} {out : Nat × Array Packed674.Sample}
    {roots : Roots} {j : Fin L.length}

theorem draw_release (l : Layer) (S : Finset Nat) (hl : L.length < logCap)
    (clean : ¬FullBad L) (cost : Opening76Ledger.bindingCost (retro roots) L < 1)
    (fresh : request c ∉ L.map Prod.fst) :
    (∑ a : Digest, Opening76Ledger.bindingCost (retro roots) (L ++ [(request c,a)])) +
      (test l L S).excess * 2^256 ≤ Opening76Ledger.bindingCost (retro roots) L * 2^256 := by
  have sm : (request c).size ≤ 40 := by
    rw [request,ByteArray.size_append,
      show (digestBytes c.st).size = 32 from c.st.size_toArray,ByteArray.size_extract]
    omega
  have hm : classify (request c) = none := by
    cases eq : classify (request c) with
    | none => rfl
    | some info =>
      obtain ⟨b,t,d,j,w⟩ := info
      exact ((Nat.not_lt_of_ge sm) (classify_bounds eq).2.2.2.2.gt_request).elim
  refine le_trans ?_ $
    Opening76Ledger.binding_step_release (q := request c) (L := L) (retro := retro roots) (retro_law roots) hl clean cost fresh hm
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (test_excess l L S) zero_le)

theorem root_prefix {a : Digest} (clean : ¬FullBad L) (atRoot : L[j.val].2 = root)
    (log : L = (pre ++ [(request c,a)]) ++ tail) (before : j.val < pre.length) :
    frozenPrefix pre root = L.take (j.val+1) ∧
    ∀ q, (q,root) ∈ L → (q,root) ∈ L.take (j.val+1) := by
  have nd : (L.map Prod.snd).Nodup := Classical.byContradiction fun e => clean (.inr (.inl e))
  have sub : pre = L.take pre.length := by rw [log,List.append_assoc,List.take_left]
  have same (i : Nat) (hi : i < pre.length) : pre[i] = L[i]'(by rw [log]; simp; omega) := by
    have e : (L.take pre.length)[i]'(by rw [← sub]; exact hi) = pre[i] := by simp only [← sub]
    rw [← e,List.getElem_take]
  have unique (i : Nat) (hi : i < L.length) (h : L[i].2 = root) : i = j.val := by
    have e : (L.map Prod.snd)[i]'(by simp [hi]) = (L.map Prod.snd)[j.val]'(by simp) := by
      simpa only [List.getElem_map,atRoot] using h
    exact nd.getElem_inj_iff.mp e
  constructor
  · have mem : root ∈ pre.map Prod.snd :=
      List.mem_map.mpr ⟨pre[j.val],List.getElem_mem before,by rw [same,atRoot]⟩
    let i := (pre.map Prod.snd).idxOf root
    have hi : i < pre.length := by simpa [i] using List.idxOf_lt_length_iff.mpr mem
    have hv : pre[i].2 = root := by
      simpa only [List.getElem_map] using List.getElem_idxOf (List.idxOf_lt_length_iff.mpr mem)
    rw [same] at hv
    have he := unique i (by rw [log]; simp; omega) hv
    change pre.take (i+1) = _
    rw [he,sub,List.take_take,min_eq_left before]
  · intro q mem
    obtain ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp mem
    have he := unique k hk (congrArg Prod.snd eq)
    exact List.mem_iff_getElem.mpr ⟨k,by rw [List.length_take]; omega,by rwa [List.getElem_take]⟩

theorem discharge (clean : ¬FullBad L) (safe : ¬Late.Bad L) (cap : L.length ≤ logCap)
    (cost : Opening76Ledger.bindingCost (retro roots) L < 1)
    (consistent : ∀ i : Fin (sites l), ∀ z, (l.point i.val).runLog L = some z → z = (x i).toNat)
    (atRoot : L[j.val].2 = root)
    (assigned : ∀ a pre tail, L = (pre ++ [(request c,a)]) ++ tail → Wire.ticket a < Opening.ticket l →
      j.val < pre.length ∧ roots l pre (request c) = root ∧
      ∃ p : Future.Plan, p.issue pre (request c) =
        (test l pre ((matchedSites l (L.take (j.val+1)) root x cs P).image Fin.val)).run ∧
        (Future.book p L).failed = false) :
    Bound l L root cs x P (j.val+1) c := by
  have good : ¬(ragBadTop28 L ∨ retro roots L) := by
    intro h
    rw [Opening76Ledger.bindingCost,ite_eq_left h] at cost
    exact lt_irrefl _ cost
  obtain ⟨top,no⟩ := not_or.mp good
  refine ⟨clean,consistent,?_⟩
  intro a pre tail log paid
  obtain ⟨before,rootEq,p,issued,live⟩ := assigned a pre tail log paid
  obtain ⟨frozen,early⟩ := root_prefix clean atRoot log before
  have stable := Opening76Bank.freeze clean safe cap log paid rootEq frozen before early top no
  have ht : ¬ragBadTop28 pre := ragNot_badTop28_of_append (suffix := [(request c,a)] ++ tail)
    (by rw [← List.append_assoc,← log]; exact top)
  exact ⟨truncHitWeight l.idx pre,exceptions l pre,p,stable,exceptions_le_truncHitWeight l ht,
    List.ne_nil_of_length_pos (by omega),issued,live⟩

end
end Trial.Entry.Opening.Trace.Auth

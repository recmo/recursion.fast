import ExtraPages
import CompactWitness

namespace Packed674.Columns14.Internal.Extra
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset BEEP Machine
open Packed674.Unified.Terminal
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section

def combined (e : Extra) (c : FClaim) : FClaim :=
  ⟨fun p => c.f p + e.claim.f p, c.v + e.target⟩

theorem combined_dec (e : Extra) (c : FClaim) (p : List E2) :
    (e.combined c).dec.1 p = c.dec.1 p + e.claim.dec.1 p := by
  simp only [combined,FClaim.dec,toE2_add']

theorem combined_mle (e : Extra) (c : FClaim) (h : Ring.Claim.Mle 21 c.dec) :
    Ring.Claim.Mle 21 (e.combined c).dec := by
  apply (multiaffine_iff_mle 21 _).mp
  apply IsMA.multiaffine
  rw [funext (e.combined_dec c)]
  exact (Grid.from_mle h).add (Grid.from_mle e.mle)

theorem combined_defect (e : Extra) (c : FClaim) (s : Stack) :
    sdef 21 (e.combined c).dec s = sdef 21 c.dec s + sdef 21 e.claim.dec s := by
  have v : (e.combined c).dec.2 = c.dec.2 + e.claim.dec.2 := toE2_add' _ _
  simp only [sdef,combined_dec,v,add_mul,sum_add_distrib]
  abel

theorem combined_word (e : Extra) (c : FClaim) (i : Addr) :
    dualWord (e.combined c) i = dualWord c i + dualWord e.claim i := by
  unfold dualWord
  simp only [physical_cube _ _ (Columns14.layout (address.symm i)).isLt,place,combined_dec]
  split <;> simp

theorem combined_projection (e : Extra) (c : FClaim) (h : Ring.Claim.Mle 21 c.dec)
    (eq : Equation) (len : eq.alphas.toList.length = 12) (size : 97 ≤ eq.poly.size) :
    project14 (e.combined c) eq = project14 c eq + project14 e.claim eq := by
  apply FE2.toE2_injective
  rw [toE2_add',project14_spec _ (e.combined_mle c h) eq len size,
    project14_spec _ h eq len size,project14_spec _ e.mle eq len size]
  simp only [column,combined_word,map_add,add_mul,sum_add_distrib,mul_add]

theorem check {x : Hdr} {r : Packed674.Compact.Result} {e : Extra} {eq : Equation}
    (ok : (r.sp.1.point.length == 15 && r.sp.2.point.length == 15 &&
      eq.alphas.size == 12 && decide (97 ≤ eq.poly.size) &&
      cachedProject r eq + Internal.project e eq == eq.required) = true) :
    eq.alphas.toList.length = 12 ∧ 97 ≤ eq.poly.size ∧
    project14 (e.combined (r.claim x)) eq = eq.required := by
  simp only [cachedProject_eq,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hb,ht⟩,len⟩,sz⟩,valid⟩ := ok
  have n : eq.alphas.toList.length = 12 := by rw [Array.length_toList,len]
  refine ⟨n,sz,?_⟩
  rw [combined_projection _ _ (r.mle x) eq n sz,
    ← fastProject_eq x r (r.mle x) eq n sz hb ht,← project_eq e eq n sz,valid]

theorem target_eq (e : Extra) (x : Hdr) (r : Packed674.Compact.Result) :
    (r.outputs x).1 + e.target = (e.combined (r.claim x)).v := by
  rw [Packed674.Compact.Result.outputs_eq]
  rfl

end
end Packed674.Columns14.Internal.Extra

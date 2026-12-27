import ExtraCombined

namespace Packed674.Shared.PrivateGrid
open RecursionFast LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Ring
open Packed674.Unified.Terminal Packed674.Columns14.Internal Packed674.Halving Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section
attribute [local irreducible] liveCache liveLay liveOk checkedData baseEntries blocks physical
  Packed674.Columns14.Internal.reduce Grid.scalar parentTerms

def tailDefect (p : HiddenEnd) (x : Hdr) (stmt : Digest) (s : Stack) (ρ : E2) :=
  Packed674.Columns14.Internal.batch (residual p x stmt s 0) ρ

theorem split_defect (p : HiddenEnd) (x : Hdr) (stmt : Digest) (s : Stack) (ρ : E2) :
    defect p x stmt s ρ = sdef 21 (Grid.scalar x p.wire) s + tailDefect p x stmt s ρ := by
  unfold defect coeffs tailDefect Packed674.Columns14.Internal.batch
  have h (u : E2) : ∑ i ∈ range 12, ρ^i * residual p x stmt s u i =
      u + ∑ i ∈ (range 12).erase 0, ρ^i * residual p x stmt s 0 i := by
    rw [← add_sum_erase _ _ (show 0 ∈ range 12 by decide),pow_zero,one_mul]
    refine congrArg₂ (· + ·) (by simp only [residual,ite_true]) (sum_congr rfl fun i hi => ?_)
    simp only [residual,ite_eq_right (mem_erase.mp hi).1]
  rw [h,h 0,zero_add]

theorem compact_defect (p : HiddenEnd) (x : Hdr) (s : Stack) (μ : E2) (a : State E2) :
    sdef 21 (Grid.Compact.combine p.sp p.wire μ x a) s =
      (∑ k, a.weights k * Grid.Compact.terms p.sp p.wire μ s k) +
        sdef 21 (Grid.scalar x p.wire) s - a.target := by
  unfold sdef Grid.Compact.combine
  simp only [add_mul,sum_mul,sum_add_distrib]
  rw [sum_comm]
  unfold Grid.Compact.terms
  simp only [mul_sum,ofK2,mul_assoc]
  abel

def extraDefect (p : HiddenEnd) (x : Hdr) (stmt : Digest) (s : Stack) (ρ : E2) (a : State E2) :=
  (∑ k, a.weights k * parentTerms s p.sp.1 k) + tailDefect p x stmt s ρ

theorem combined_holds (p : HiddenEnd) (x : Hdr) (stmt : Digest) (s : Stack)
    (ρ μ : E2) (a : State E2) (c : FClaim) (e : Extra)
    (base : c.dec = Grid.Compact.combine p.sp p.wire μ x a)
    (ext : sdef 21 e.claim.dec s = extraDefect p x stmt s ρ a) :
    (e.combined c).dec.Holds 21 s ↔ EndClaim.holds x stmt s ⟨p,ρ,μ,a⟩ := by
  rw [holds_iff_sdef,Extra.combined_defect,base,ext,compact_defect]
  simp only [EndClaim.holds,slices,extraDefect,mul_add,sum_add_distrib,split_defect]
  rw [← sub_eq_zero (a := _ + (_ + _)) (b := a.target)]
  apply iff_of_eq
  apply congrArg (· = (0:E2))
  abel

theorem pack_dec (r : Output) (μ : FE2) (a : State FE2) (x : Hdr) :
    ((pack r μ a).claim x).dec = Grid.Compact.combine (decodeEnd r).sp
      (decodeEnd r).wire μ.toE2 x (Packed674.Compact.Batch.decode a) := by
  rw [Packed674.Compact.Result.claim,Grid.Compact.combine_decode]
  simp only [pack,decodeEnd,HiddenEnd.wire,Wire.FastResult.decode,toE2_one']

/-- The remaining identity involves only the extra terms emitted by reduce.
The compact scalar contributes exactly the constant coefficient. -/
def Reduced (x : Hdr) (stmt : Digest) (s : Stack) (r : Output) (ρ μ : FE2)
    (a : State FE2) : Prop :=
  let e := Packed674.Columns14.Internal.reduce (pack r μ a) stmt r.link ρ
  e.linear (Extra.restrict (fun i => algebraMap K E2 (s i))) - e.target.toE2 =
    extraDefect (decodeEnd r) x stmt s ρ.toE2 (Packed674.Compact.Batch.decode a)

theorem captured_holds (x : Hdr) (stmt : Digest) (s : Stack) (raw : ByteArray)
    (out : Packed674.Compact.Result × Extra)
    (generated : ∀ (r : Output) (ρ μ : FE2) (a : State FE2), Shape (decodeEnd r) →
      Reduced x stmt s r ρ μ a)
    (ok : (out.2.combined (out.1.claim x)).dec.Holds 21 s) :
    ∀ e, captured stmt raw out e → Shape e.p → e.holds x stmt s := by
  rintro _ ⟨r,ρ,μ,a,rfl,rfl⟩ shape
  refine (combined_holds (decodeEnd r) x stmt s ρ.toE2 μ.toE2
    (Packed674.Compact.Batch.decode a) _ (Packed674.Columns14.Internal.reduce (pack r μ a) stmt r.link ρ)
    (pack_dec r μ a x) ?_).mp ok
  rw [Extra.on_stack]
  exact generated r ρ μ a shape

end
end Packed674.Shared.PrivateGrid

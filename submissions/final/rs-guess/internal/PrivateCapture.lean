import PrivateFront

namespace Packed674.Shared.PrivateGrid
open RecursionFast LeanVM.Parameters Lvm Lvm.E2V Lvm.FS Lvm.Replay
open Lvm6 Lvm6.V Lvm6.KBB Lvm6.Tower32
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid
open Packed674.Columns14.Internal
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
attribute [local irreducible] liveCache liveLay liveOk checkedData baseEntries blocks Packed674.Columns14.Internal.physical
  checkedMatrix Packed674.Columns14.Internal.reduce

theorem padding_dec (c : KClaimF) :
    (parentPadding c).toE2 = padding c.dec := by
  simp only [parentPadding,padding,KClaimF.dec,List.foldl_cons,List.foldl_nil,eqAtFB_eq,
    toE2_mul',toE2_add',toE2_zero',toE2_arr_getD,toE2_eqAtF]

theorem adjusted_dec_opt (top : Bool) (c : KClaimF) :
    (adjustedOpt top c).toE2 = Batch.target top c.dec := by
  rw [adjustedOpt,Placement.paddingOpt_eq]
  exact adjusted_dec _ _

def pack (r : Output) (μ : FE2) (a : Halving.State FE2) : Packed674.Compact.Result :=
  ⟨r.sp,⟨r.ry,r.wEval,1,r.full⟩,μ,a⟩

def captured (stmt : Digest) (_ : ByteArray) (result : Packed674.Compact.Result × Extra)
    (e : EndClaim) : Prop :=
  ∃ (r : Output) (ρ μ : FE2) (a : Halving.State FE2),
    result = (pack r μ a,reduce (pack r μ a) stmt r.link ρ) ∧
    e = ⟨decodeEnd r,ρ.toE2,μ.toE2,Packed674.Compact.Batch.decode a⟩

theorem capture_twin (stmt : Digest) (valid : liveOk = true) :
    Twin (captured stmt) front (capture stmt) := by
  unfold front capture
  refine tw_bindG (checked_rounds valid) fun r => ?_
  refine tw_bindG (tw_e2Sample 4) fun ρ => ?_
  refine tw_bindG (tw_e2Sample 2) fun μ => ?_
  let c := adjustedOpt false r.sp.1 + parentPadding r.sp.1 +
    μ * adjustedOpt true r.sp.2 + (μ*μ)*r.wEval
  have eq : c.toE2 = incoming (decodeEnd r) μ.toE2 := by
    simp only [c,incoming,decodeEnd,toE2_add',toE2_mul',padding_dec,adjusted_dec_opt]
  rw [← eq]
  refine tw_bindG (Packed674.Compact.Batch.verify_twin c) fun a => ?_
  exact twin_ret _ (b := fun _ => (pack r μ a,reduce (pack r μ a) stmt r.link ρ))
    fun _ => ⟨r,ρ,μ,a,rfl,rfl⟩

end Packed674.Shared.PrivateGrid

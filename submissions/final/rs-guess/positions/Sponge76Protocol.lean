import Sponge76Execution

namespace Trial.Entry.Capture.Sponge
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open LeanVM.Parameters Lvm6.Ring32 Lvm6.Ring Lvm6.KBB
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Placement Packed674.BEEP
open Lvm6.K LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
noncomputable section

variable (z : Idx → E2)

open Lvm.ASM Lvm.KG Lvm.KSponge RecursionFast.Keccak
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound

def protocol (R : Prop) :
    Spec SPB.spongeBodyB (fun _ => ¬ (valid z ∧ R))
      (fun sp _ => SpongeShapeB 12 sp ∧ ¬ (SpongeClaimsB 12 25 (spongeColumn z) (outWord z) sp ∧ R))
      Params17BS.εIB_enn 0 0 :=
  (spongeSpecMulti 12 25 (by decide) (by decide) (by decide)
    (fun _ => (Set.univ : Set Unit)) (fun _ _ _ => rfl) (fun _ => by simp)
    (fun _ => spongeColumn z) (fun _ => outWord z) (fun _ => R)).some.mono
    (fun _ hp _ _ ⟨mid,out,r⟩ => hp ⟨⟨mid,out⟩,r⟩)
    (fun _ _ hp => ⟨hp.1,hp.2 () (Set.mem_univ _)⟩)
    Params17BS.eps25_le_εIB le_rfl le_rfl

theorem trace_word (r l : Nat) (hl : l < 17) (h : 17*r+l < 34643) :
    msgWord z r l = unpackStack32 (Bridge.unpack z) (950272+17*r+l) := by
  have hr : r < (if l < 14 then 2038 else 2037 : Nat) := by split <;> omega
  unfold msgWord messageData region
  rw [ite_eq_left (by omega : 0 ≤ r ∧ r < 0+(if l < 14 then 2038 else 2037 : Nat)),
    ite_eq_right (by omega : ¬ (2038 ≤ r ∧ r < 2038+449)),
    ite_eq_right (by omega : ¬ (2487 ≤ r ∧ r < 2487+1)),Nat.sub_zero,add_zero,add_zero]
  split
  · rw [traceLane,ite_eq_right (by omega),ite_eq_right (by omega),add_zero]
  · rw [add_zero]

def traceWords (i : Nat) := K.lane (unpackStack32 (Bridge.unpack z) (950272+i))

def traceStream :=
  List.ofFn fun i : Fin 277144 =>
    (traceWords z (i.val/8) >>> (8*(i.val%8)).toUInt64).toUInt8

theorem trace_stream :
    streamOf (msgBytes (msgWord z)) 277144 = traceStream z := by
  unfold streamOf traceStream
  apply congrArg List.ofFn
  funext i
  have hi := i.isLt
  simp only [msgBytes,rate,traceWords]
  rw [trace_word z _ _ (by omega) (by omega),
    show 950272+17*(i.val/136)+i.val%136/8=950272+i.val/8 by omega,
    show i.val%136%8=i.val%8 by omega]

theorem trace_pad_word (l : Nat) (hl : 14 ≤ l) :
    msgWord z 2037 l = traceLane l := by
  simp only [msgWord,messageData,region,ite_eq_right (not_lt.mpr hl),
    ite_eq_right (by decide : ¬ (0 ≤ 2037 ∧ 2037 < 0+2037)),
    ite_eq_right (by decide : ¬ (2038 ≤ 2037 ∧ 2037 < 2038+449)),
    ite_eq_right (by decide : ¬ (2487 ≤ 2037 ∧ 2037 < 2487+1)),
    ite_eq_left (by decide : 2037 ≤ 2037 ∧ 2037 < 2037+1),zero_add,add_zero]

theorem trace_pad : PadOk (msgBytes (msgWord z)) 277144 := by
  have bytes : ∀ i : Fin 24, msgBytes (fun _ => traceLane) 2037 ((277144+i.val)%136) =
      padAt 277144 (277144+i.val) := by decide
  intro p lo hi
  change p < 277168 at hi
  have h := bytes ⟨p-277144,by omega⟩
  dsimp only at h
  rw [show 277144+(p-277144)=p by omega] at h
  rw [← h,show p/rate=2037 by unfold rate; omega,msgBytes,
    trace_pad_word z _ (by unfold rate; omega)]
  rfl

theorem trace_digest (good : valid z) (tr : Trace)
    (encoded : traceStream z = tagTrace :: traceBytes tr) :
    stDigest (rowState z 2037) = traceDigest tr := by
  refine traceDigest_of_KS 12 _ _ _ _ (relation z good) 277144 (by decide) ?_ (trace_pad z)
    tr ((trace_stream z).trans encoded)
  intro i hi hu
  change i < 2038 at hu
  simp [continuation,show 1 ≤ i by omega,hu]

end
end Trial.Entry.Capture.Sponge

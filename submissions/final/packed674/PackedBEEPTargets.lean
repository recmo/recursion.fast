import PackedBEEPLoop
import CompactBVerify

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Lvm6.Balanced Adaptive Lvm6.CompactB
open Machine.Future Wire
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind
set_option maxRecDepth 7000
set_option maxHeartbeats 650000
open scoped Classical
noncomputable section

variable {L : Log} {c t : Cursor}

def putTarget (j : Nat) (ss : Array Packed674.Sample) :
    Read (ForInStep (Array Packed674.Sample)) := do
  let y ← Wire.field
  return .yield (ss.modify j fun s => {s with target := y})

def targets : List Nat → Array Packed674.Sample → ByteArray → Array Packed674.Sample
  | [],ss,_ => ss
  | j::js,ss,v => targets js (ss.modify j fun s => {s with target := readE (v.extract 0 16) 0})
    (v.extract 16 v.size)

theorem targets_cons (js : List Nat) (ss : Array Packed674.Sample) (j : Nat)
    (a b : ByteArray) (ha : a.size = 16) :
    targets (j::js) ss (a ++ b) = targets js (ss.modify j fun s => {s with target := readE a 0}) b := by
  rw [targets,ByteArray.extract_append_left_exact _ _ _ _ ha.ge,
    ByteArray.extract_append_right_exact _ _ _ _ ha.le,ByteArray.size_append,← ha,Nat.sub_self,
    Nat.add_sub_cancel_left,ByteArray.extract_zero_size,ByteArray.extract_zero_size]

theorem targets_exact (js : List Nat) (ss out : Array Packed674.Sample)
    (h : Success L (forIn js ss putTarget) c out t) :
    ∃ buf, t.pending = c.pending ++ buf ∧ out = targets js ss buf := by
  induction js generalizing c ss with
  | nil =>
    rw [List.forIn_nil] at h
    obtain ⟨rfl,rfl⟩ := pure_ok h
    exact ⟨.empty,ByteArray.append_empty.symm,rfl⟩
  | cons j js ih =>
    rw [List.forIn_cons] at h
    obtain ⟨v,u,hv,h⟩ := success_bind h
    unfold putTarget at hv
    obtain ⟨y,e,hy,ret⟩ := success_bind hv
    obtain ⟨rfl,rfl⟩ := pure_ok ret
    unfold Wire.field at hy
    obtain ⟨bs,a,ha,ret⟩ := success_bind hy
    obtain ⟨rfl,rfl⟩ := pure_ok ret
    obtain ⟨_,_,len,rfl⟩ := take_ok ha
    obtain ⟨buf,same,eq⟩ := ih _ h
    exact ⟨bs ++ buf,same.trans ByteArray.append_assoc,eq.trans (targets_cons _ _ _ _ _ len).symm⟩

def seedSamples (ds : Draw 30) (buf : ByteArray) :=
  targets (List.range' 0 6) (rawSamples ds) buf

end
end Packed674.BEEP

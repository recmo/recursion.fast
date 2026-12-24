import JointInner
import Fast

/- Standalone diagnostic for a joint intermediate, never the challenge entry.
   Only V and qV are used by the local signed file checker. -/
namespace Packed674.JointInner
open RecursionFast Lvm6.Inner4Ary Packed674.Machine
set_option autoImplicit false

def optimized (vk c : Digest) (pi : Proof) : OProg Bool :=
  match parse pi with
  | none => .ret false
  | some p =>
    let v := VInner4Fast (guardGate4 Unary.Fast.decideInner) vk
    Joint.select p.a p.b c ((v p.a p.left).bind fun ok =>
      if ok then v p.b p.right else .ret false)

theorem optimized_eq : optimized = verify := by
  funext vk c pi
  simp only [optimized, verify, core, inner, Unary.Fast.decideInner_eq]
  all_goals cases parse pi <;> rfl

def diagnostic : Submission :=
  { candidate packedProgram with V := optimized, qV := 2880 }

theorem diagnostic_secure (vk : Digest) :
    KS (Rel (Lvm.T.accV Packed674.succinct vk)) (diagnostic.V vk)
      (extract packedProgram) errorCap diagnostic.qV := by
  unfold diagnostic
  rw [optimized_eq]
  exact secure packedProgram vk

end Packed674.JointInner

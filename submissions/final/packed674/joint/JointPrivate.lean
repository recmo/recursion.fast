import JointWitness
import Unary

namespace Packed674.JointInner
open RecursionFast
set_option autoImplicit false

/-- Only the argument bytes, answers and one signature are private inputs.
    The verifier reconstructs each query in order from the corresponding
    argument and preceding answers. -/
def restore (vk : Digest) (π : Proof) (answers : List Digest) (sig : Sig) : Option Signed := do
  let p ← parse π
  let x ← Unary.derive (fun _ => inner vk p.a p.left) (answers.take 886)
  let y ← Unary.derive (fun _ => inner vk p.b p.right) (answers.drop 886)
  return ⟨π, x ++ y, sig⟩

theorem restore_exact (vk : Digest) (π : Proof) (p : Pair) (x y : Trace) (sig : Sig)
    (read : parse π = some p) (len : x.length = 886)
    (left : (inner vk p.a p.left).runSeq x = some true)
    (right : (inner vk p.b p.right).runSeq y = some true) :
    restore vk π ((x ++ y).map Prod.snd) sig = some ⟨π, x ++ y, sig⟩ := by
  have n : (x.map Prod.snd).length = 886 := by simpa using len
  have l := Unary.derive_exact (fun _ => inner vk p.a p.left) x left
  have r := Unary.derive_exact (fun _ => inner vk p.b p.right) y right
  simp only [restore, read, Option.bind_eq_bind, Option.bind_some, List.map_append,
    ← n, List.take_left, List.drop_left, l, r]
  rfl

theorem one_sponge (x y : Trace) :
    traceDigest (x ++ y) = keccakDigest (tagTrace :: (traceBytes x ++ traceBytes y)) := by
  simp [traceDigest, traceBytes]

end Packed674.JointInner

import Projection76
import DynamicMatrix76Fast

namespace Trial.Entry.Public
open RecursionFast RecursionFast.WitnessSending Lvm Lvm.T Packed674
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

-- The template is fixed before the statement, proof or oracle is supplied.
def reader (t : DynamicMatrix.Template) : Reader :=
  Capture.publicReader (DynamicMatrix.evaluate t)

def branches (t : DynamicMatrix.Template) : SProg :=
  dispatch true (reader t)

def verify (t : DynamicMatrix.Template) : SProg := Vwith (branches t)

theorem queries_le (t : DynamicMatrix.Template) (vk c : Digest) (pi : Proof)
    (H : ByteArray → Digest) :
    ((verify t vk c pi).queries H).length ≤ 16384 :=
  queries true (reader t) vk H c pi

theorem complete (t : DynamicMatrix.Template) (S : Submission)
    (hv : S.V = verify t) (hq : S.qV = 16384)
    (hp : S.P = fun _ _ w => .ret (encodeF w)) (vk : Digest) :
    CompleteWithError (Rel (S.acc vk)) (S.P vk) (S.V vk) 0 :=
  fallback true (reader t) S hv hq hp vk

theorem acc (t : DynamicMatrix.Template) (S : Submission) (hv : S.V = verify t)
    (hq : S.qV = 16384) : S.acc = accV (branches t) := acc_eq (branches t) S hv hq

end Trial.Entry.Public

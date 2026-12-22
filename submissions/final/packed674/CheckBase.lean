import PackedTensor
import Solution
import PackedDecode
import PackedDot
import PackedVerifier

example : RecursionFast.logCap = 2^120 := rfl
example : Lvm6.Params17BS.logCapBits = 120 := rfl
#print axioms RecursionFast.Challenge.certified
#print axioms Packed674.decoded_batch_bound
#print axioms Packed674.decode_pack
#print axioms Packed674.initial_correct
#print axioms Packed674.Front.factored_eq
#print axioms Packed674.queries
#print axioms Packed674.completeness
#print axioms Packed674.paid_batch_bound
#print axioms Packed674.tensor

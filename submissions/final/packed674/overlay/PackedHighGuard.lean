import PackedRow

namespace Packed674
open RecursionFast Lvm

-- The folded row has degree at most four. Each target must use a higher
-- coefficient so its equality to a fixed row is a nontrivial point test.
def highBlock (π : Proof) (off : Nat) : Bool :=
  (List.range 4).any fun j => decide (readE π (off + 16*j) ≠ 0)

def highGuard (π : Proof) : Bool :=
  highBlock π 7232 && highBlock π 12872 && highBlock π 19280

end Packed674

import PrivatePrefix

/- Resource model only. The production submission does not import this module. -/
namespace Packed674.Columns14.SparseCost
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Machine Machine.Chain
  Machine.Chain.Private PrivatePrefix

-- Restore one missing bit from three exception indices. All destinations
-- are static, including for invalid indices.
def fixBit (i j k : Nat) : XIR :=
  .seq (.blk [.const 211 (toWord (denseBase+j)), .const 212 (toWord i),
      .op .eq 213 208 212, .op .eq 214 209 212, .op .or 213 213 214,
      .op .eq 214 210 212, .op .or 213 213 214, .const 214 (toWord k),
      .op .shl 213 213 214])
    (.seq (.load 212 211) (.seq (.blk [.op .or 212 212 213]) (.store 211 212)))

def fixes : List (Nat × Nat) → Nat → Nat → XIR
  | [], _, _ => .blk []
  | (n,w)::xs, i, j =>
    if w = 0 then fixes xs i (j+2*n)
    else
      let rest := fixes xs (i+1) (j+2*n+1)
      if 8 ≤ i ∧ i < 93 then .seq (fixBit i (j+2*n) w) rest else rest

def patch : XIR :=
  let pos := 8*3688 + 425 - 48
  .seq (recoverWord pos 7 208) (.seq (recoverWord (pos+7) 7 209)
    (.seq (recoverWord (pos+14) 7 210) (fixes Internal.tripleSlots 0 32)))

-- Tag 11 now uses the triple plan with a patch. Tag 01 uses it unmodified.
def alternative : XIR :=
  .seq secondCode (.seq (.ite rE
    (.seq (recoverList tripleFront.zipIdx) (.seq selectCode (.ite rE patch (.blk []))))
    (.seq selectCode (.ite rE (recoverList narrowFront.zipIdx)
      (recoverList normalFront.zipIdx)))) commonCode)

#eval sizeIR patch
#eval sizeIR alternative - sizeIR restoreCode
#eval cost alternative 0 - cost restoreCode 0
end Packed674.Columns14.SparseCost

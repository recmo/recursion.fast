import PrivateAccumulator
open Packed674 Packed674.PrivateAccumulator
#print axioms Packed674.PrivateAccumulator.bound_claim
#print axioms Packed674.PrivateAccumulator.same_terms

def main (args : List String) : IO Unit := do
  let bytes ← IO.FS.readBinFile (args.headD "acc.bin")
  unless bytes.size == 720 do throw (IO.userError "expected 90 words")
  let w := fun i => (Layer.little bytes (8*i) 8).toUInt64
  let t₀ ← IO.monoNanosNow
  let pt := point w 0
  let y := eval pt
  unless y == atWord w 0 44 do throw (IO.userError "private evaluation mismatch")
  unless bytesE y == bytes.extract 704 720 do throw (IO.userError "word encoding mismatch")
  let t₁ ← IO.monoNanosNow
  IO.println s!"Local claim evaluation including decoding and comparison took {t₁-t₀} ns"
  IO.println "Matched the private 44-coordinate evaluation and both claimed limbs"

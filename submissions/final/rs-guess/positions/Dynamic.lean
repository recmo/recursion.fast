import Matrix

namespace Trial
open Lvm Lvm6.Inner4Ary Packed674.Unified RecursionFast

-- Interpreter timing of dynamic inputs only. No fixed row enumeration or
-- projection. Force every generated coefficient with a checksum.
def prepare (os : List Open4Q) (c : Config) (salt : Nat) : Nat := Id.run do
  let a := os[0]!
  let b := os[1]!
  let x := 2^255 + 13*salt
  let y := 2^250 + 7*salt
  let w := bytes ((512-c.ga-c.gb+7)/8) (pack c.ga c.gb x y)
  let H := fun q => Keccak.digestB (bytes 32 42 ++ q)
  let some (da,db) := (reveal c.ga c.gb ((a.t+a.per-1)/a.per) ((b.t+b.per-1)/b.per) w).run H
    | return 0
  let mut sum := 0
  for (o,ds,d) in [(a,da,15),(b,db,9)] do
    for digest in ds do sum := sum ^^^ digest
    for i in positions o ds do
      for j in [0:o.path4] do sum := sum + (i >>> (2*j))%4
      sum := sum + capChunkOffset4 (i >>> (2*o.path4))
      let ws := factors i
      let bs := basis ws (if d == 15 then 3 else 9)
      if d == 15 then
        for j in [0:15] do sum := sum + (1+ws[j]!).val.toNat
      else
        for v in bs do sum := sum + v.val.toNat
      for j in [0:if d == 15 then 7 else 6] do
        sum := sum + (fastMul ws[d]! bs[j]!).val.toNat
  return sum

def measure (c : Config) : IO Unit := do
  let os := opensOnly4 c.shape.levels (items c.shape)
  let mut times := #[]
  let mut s := 0
  for i in [1:18] do
    let start ← IO.monoNanosNow
    s := s + prepare os c i
    times := times.push ((← IO.monoNanosNow)-start)
  IO.println s!"{c.h} {c.a} {c.b} {(times.qsort (· < ·))[8]!} {s % 65536}"

#eval measure ⟨20,31,20,20,20,true,22,6⟩
#eval measure ⟨21,31,19,20,16,true,22,6⟩
#eval measure ⟨19,31,22,20,20,true,22,6⟩
#eval measure ⟨20,32,21,17,14,true,22,6⟩
#eval measure ⟨18,31,25,20,18,true,22,6⟩
#eval measure ⟨20,31,21,20,14,true,22,6⟩
end Trial

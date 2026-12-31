"""Emit an isolated Lean dot-loop experiment from the staged private sources."""
from pathlib import Path
import sys

base = Path(sys.argv[1])
src = (base / "Lvm6VPhiE8.lean").read_text()
mul = (base / "Lvm6VMulB.lean").read_text()

def section(s, a, b):
    i = s.index(a)
    return s[i:s.index(b, i)]

print("import Std\nset_option maxHeartbeats 600000\n")
print(section(src, "structure GatherFactor where", "@[inline] def prepareGatherFactor"))
print(section(src, "theorem usize_toNat_ofNat_lt", "theorem usize_32_le_numBits").replace("ℕ", "Nat"))
word = section(mul, "@[inline] def bmul64 ", "/-- The bit reversal")
print(word)
names = ["re", "im", "mix", "reversedRe", "reversedIm", "reversedMix"]
print("structure Masks where")
for name in names:
    for i in range(4):
        print(f"  {name}{i} : UInt64")
print("def pack (x : GatherFactor) : Masks := ⟨")
print(",\n".join(f"  x.{name} &&& 0x{str(1<<i)*16}" for name in names for i in range(4))+"⟩")
for mode in [1, 2]:
    args = "(x0 x1 x2 x3 " + ("y" if mode == 1 else "y0 y1 y2 y3") + " : UInt64)"
    print(f"@[inline] def masked{mode} {args} : UInt64 :=")
    print(word[word.index("  let y0" if mode == 1 else "  (((x0"):])
    for name in names:
        args = " ".join(f"(pack a).{name}{i}" for i in range(4))
        args += " " + (f"b.{name}" if mode == 1 else " ".join(f"(pack b).{name}{i}" for i in range(4)))
        print(f"example (a b : GatherFactor) : masked{mode} {args} = bmul64 a.{name} b.{name} := rfl")

loop = section(src, "@[specialize] private def dotGFArrUGo", "private theorem dotGFArrUGo_eq")
# Keep the six accumulators observable. Omit the common FE2 reduction.
loop = loop.replace("by_contra hn;", "apply Classical.byContradiction; intro hn;")
loop = loop.replace(" : FE2 :=", " : GatherFactor :=").replace("U6.fin ⟨", "⟨")
for mode in range(3):
    left, right = ("Masks" if mode else "GatherFactor"), ("Masks" if mode == 2 else "GatherFactor")
    body = loop.replace("dotGFArrUGo", f"dot{mode}").replace(
        "(A B : @& Array GatherFactor)", f"(A : @& Array {left}) (B : @& Array {right})")
    for name in names:
        if mode:
            args = " ".join(f"a.{name}{i}" for i in range(4))
            args += " " + (f"b.{name}" if mode == 1 else " ".join(f"b.{name}{i}" for i in range(4)))
            body = body.replace(f"bmul64 a.{name} b.{name}", f"masked{mode} {args}")
    assert body.count("bmul64" if not mode else f"masked{mode}") == 6
    print(body)
    print(f"""@[noinline] def bench{mode} (a : Array {left}) (b : Array {right}) (n : Nat) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  for i in [:160000] do
    let j := USize.ofNat ((i*13)%384)
    let k := USize.ofNat n
    if h : (0 : USize).toNat + k.toNat ≤ a.size ∧ j.toNat + k.toNat ≤ b.size ∧
        a.size < 1073741824 ∧ b.size < 1073741824 then
      let z := dot{mode} a b 0 j k h.1 h.2.1 h.2.2.1 h.2.2.2 0 0 0 0 0 0
      acc := acc + z.re + z.im + z.mix + z.reversedRe + z.reversedIm + z.reversedMix
  return acc""")

print("""
def gen (i : Nat) : GatherFactor :=
  let v := fun j => (i+j).toUInt64 * 0x9e3779b97f4a7c15
  ⟨v 1,v 3,v 7,v 9,v 11,v 13⟩

def main : IO Unit := do
  let a := (Array.range 64).map gen
  let b := (Array.range 450).map fun i => gen (i+64)
  let x := a.map pack
  let y := b.map pack
  for n in [5,12,13,16,25,64] do
    let mut times : Array (Array Nat) := #[#[],#[],#[]]
    let mut check := none
    for i in [:9] do
      for j in [:3] do
        let mode := (i+j)%3
        let start ← IO.monoNanosNow
        let z := match mode with
          | 0 => bench0 a b n
          | 1 => bench1 x b n
          | _ => bench2 x y n
        let elapsed := (← IO.monoNanosNow) - start
        if let some prev := check then
          unless prev == z do throw <| IO.userError "inconsistent result"
        check := some z
        times := times.modify mode (·.push elapsed)
    IO.println s!"{n} {times.map fun t => (t.qsort (· < ·))[4]!} {check}"
""")

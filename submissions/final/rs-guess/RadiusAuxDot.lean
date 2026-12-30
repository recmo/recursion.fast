/- Natural arithmetic for two endpoint sums. The packed input used for
timing is a local diagnostic. Each row has up to 31 terms. -/
namespace RadiusAuxDot

def Q : Nat := 2^63
def K : Nat := 2^168
def B : Nat := 2^176

def count (r : Nat) := Nat.mod r 32
def cash (r : Nat) := Nat.mod (Nat.shiftRight r 5) (2^169)
def entry (r i : Nat) := Nat.shiftRight r (Nat.add 174 (Nat.mul i 224))
def weight (v : Nat) := Nat.mod v (2^96)
def left (v : Nat) := Nat.mod (Nat.shiftRight v 96) (2^64)
def right (v : Nat) := Nat.mod (Nat.shiftRight v 160) (2^64)

def run (r n : Nat) :=
  Nat.rec (motive := fun _ => Nat × Nat)
    (Nat.mul (cash r) (Nat.add B 1), K)
    (fun i a =>
      let v := entry r i
      let w := weight v
      let x := Nat.add (left v) (Nat.mul B (right v))
      (Nat.add a.1 (Nat.mul w x), Nat.add a.2 (Nat.mul w Q))) n

def check (r : Nat) :=
  let a := run r (count r)
  Nat.blt a.2 (Nat.mod a.1 B) && Nat.blt a.2 (Nat.div a.1 B)

end RadiusAuxDot

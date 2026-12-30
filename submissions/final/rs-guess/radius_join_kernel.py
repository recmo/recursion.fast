"""Measure the block join from RadiusJump.md with Lean kernel reduction."""
from radius_kernel import HEADER, profile

UNIT = 10**11
SOURCE = """
structure Mass where
  x : Nat
  y : Nat

def addM (a b : Mass) : Mass := ⟨Nat.add a.x b.x, Nat.add a.y b.y⟩
def timesM (a : Mass) (n : Nat) : Mass := ⟨Nat.mul a.x n, Nat.mul a.y n⟩
def mulM (bias : Nat) (a b : Mass) : Mass :=
  let prod := fun x y : Nat => Nat.div (Nat.add (Nat.mul x y) bias) 100000000000
  ⟨prod a.x b.x, Nat.add (prod a.x b.y) (prod a.y b.x)⟩

structure Blk where
  len : Nat
  last : Mass
  sum : Mass
  weighted : Mass

def twice (bias : Nat) (a : Blk) : Blk :=
  ⟨Nat.add a.len a.len, mulM bias a.last a.last,
   addM a.sum (mulM bias a.last a.sum),
   addM a.weighted (mulM bias a.last (addM a.weighted (timesM a.sum a.len)))⟩

def checksum (steps y bias : Nat) : Nat :=
  let p : Mass := ⟨Nat.sub 100000000000 y, y⟩
  let init : Blk := ⟨1,p,p,⟨0,0⟩⟩
  let b := Nat.rec (motive := fun _ => Blk) init (fun _ a => twice bias a) steps
  b.last.x + b.last.y@SUM@

def both (steps y : Nat) := checksum steps y 0 + checksum steps y 99999999999
"""


def checksum(steps, y, bias, power_only=False):
    def mul(a,b):
        return (a*b+bias)//UNIT

    def product(x,y,u,v):
        return mul(x,u), mul(x,v)+mul(y,u)

    x = s = UNIT-y
    t = y
    u = v = 0
    for i in range(steps):
        a,b = product(x,y,u+(s << i),v+(t << i))
        u,v = u+a,v+b
        a,b = product(x,y,s,t)
        s,t = s+a,t+b
        x,y = product(x,y,x,y)
    return x+y if power_only else x+y+s+t+u+v


def benchmark(steps,count=96,*,power_only=False):
    extra = "" if power_only else " + b.sum.x + b.sum.y + b.weighted.x + b.weighted.y"
    source = HEADER + SOURCE.replace("@SUM@", extra)
    for j in range(count):
        y = (j+40)*10**6
        expected = sum(checksum(steps,y,bias,power_only) for bias in (0,UNIT-1))
        source += f"theorem step{j} : both {steps} {y} = {expected} := by decide +kernel\n"
    return profile(source)


if __name__ == "__main__":
    for power_only in (False, True):
        for n in (0, 6, 12):
            print("powers" if power_only else "full", n, "doublings per endpoint, ms for 96 endpoints",
                  benchmark(n, power_only=power_only), flush=True)

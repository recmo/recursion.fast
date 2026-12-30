"""Compare secant and mean calculations for the squared radius in RadiusCoarse.md."""
from radius_kernel import HEADER, profile

SOURCE = """
def maximum (a b : Nat) := Nat.add a (Nat.sub b a)
def square (u a b : Nat) :=
  let v := maximum (Nat.sub u a) (Nat.sub b u)
  Nat.mul v v

def sec (x y lo hi a b : Nat) :=
  let p := square x a b
  let q := square y a b
  let d := Nat.sub y x
  let base := Nat.mul 20 x
  let gain := Nat.mul (Nat.sub q p) (Nat.sub hi base)
  let loss := Nat.mul (Nat.sub p q) (Nat.sub lo base)
  Nat.sub (Nat.add (Nat.mul 20 p) (Nat.div (Nat.add gain (Nat.sub d 1)) d))
          (Nat.div loss d)

def meanSquare (i : Nat) :=
  let lo := Nat.add 2940000 (Nat.mul i 57)
  let a := Nat.add 2800000 (Nat.mul i 313)
  let b := Nat.add 2900000 (Nat.mul i 297)
  let v := maximum (Nat.sub (Nat.add lo 1) a) (Nat.sub b lo)
  Nat.mul 20 (Nat.mul v v)

def secant (i : Nat) :=
  let x := Nat.add 2000000 (Nat.mul i 71)
  let y := Nat.add 4000000 (Nat.mul i 43)
  let lo := Nat.add 58800000 (Nat.mul i 1140)
  let a := Nat.add 2800000 (Nat.mul i 313)
  let b := Nat.add 2900000 (Nat.mul i 297)
  sec x y lo (Nat.add lo 1) a b

def batch (n start : Nat) :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i acc => Nat.add acc (@CALC@ (Nat.add start i))) n
"""


def sample(i, mean):
    x,y = 2000000+71*i,4000000+43*i
    lo = 58800000+1140*i
    a,b = 2800000+313*i,2900000+297*i
    assert 20*x <= lo < lo+1 <= 20*y
    if mean:
        return 20*max(0,(lo+20)//20-a,b-lo//20)**2
    def square(u):
        return max(0,u-a,b-u)**2
    p,q = square(x),square(y)
    z = lo+int(p<=q)
    return (p*(20*y-z)+q*(z-20*x)+y-x-1)//(y-x)


def benchmark(n,mean):
    source = HEADER + SOURCE.replace("@CALC@", "meanSquare" if mean else "secant")
    for j in range(24):
        start = 128*j
        expected = sum(sample(i,mean) for i in range(start,start+n))
        source += f"theorem batch{j} : batch {n} {start} = {expected} := by decide +kernel\n"
    return profile(source)


if __name__ == "__main__":
    for mean in (False,True):
        for n in (0,64,128):
            print("mean" if mean else "secant", n*24, "calls, ms", benchmark(n,mean), flush=True)

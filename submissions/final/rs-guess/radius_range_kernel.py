"""Profile directed range arithmetic on samples from the accepted cover."""
import ctypes
from radius_kernel import HEADER, profile


def measure(kernel,middle):
    from radius_batch import LANES
    counts = (ctypes.c_int64*3)()
    kernel.range_layout.restype = None
    kernel.range_layout.argtypes = [ctypes.POINTER(ctypes.c_int64),ctypes.c_int64]
    kernel.range_layout(counts,LANES)
    print("ranges, unperturbed endpoints, batches by range",*counts,flush=True)
    n = 192
    row = ctypes.c_int64*57
    data = (row*n)()
    kernel.sample_ranges.argtypes = [ctypes.POINTER(row),ctypes.c_int64]
    if not kernel.sample_ranges(data,n):
        raise ValueError("insufficient sample")
    check([list(r) for r in data],middle)

SOURCE = """
local infixl:65 " ⊞ " => Nat.add
local infixl:65 " ⊟ " => Nat.sub
local infixl:70 " ⊠ " => Nat.mul
local infixl:70 " ⊘ " => Nat.div
def U : Nat := 100000000000
def Y : Nat := 10000000000
def P : Nat := 10000000
def K : Nat := 4294967296
def W : Nat := 4611686018427387904
def up (x d : Nat) := (x⊞d⊟1)⊘d
def pack (x y : Nat) : Nat := Nat.add x (Nat.shiftLeft y 64)
def tailScore (r dl dh rate eta low high first last : Nat) :=
  let base := r⊠(K⊞P)
  let bot := base ⊟ up high 10000 ⊟ r⊠dl
  let tip := base ⊟ low⊘10000 ⊞ r⊠dh
  let fromLow := tip ⊞ r⊠(up first 10000 ⊞ dl) ⊟ base
  let toHigh := base ⊞ r⊠dh ⊟ (bot ⊞ r⊠(last⊘10000))
  let scatter := up (fromLow⊠toHigh) r
  let history := up (rate⊠(tip⊟r⊠K)) U
  let v := scatter ⊞ up (eta⊠history⊠P) 500
  pack (bot⊞W⊟r⊠K) (pack (tip⊞W⊟r⊠K) (pack (bot⊘r) (pack (up tip r) v)))

def endpoint (r g2 g3 rate2 rate1 eta
    x X1 y Y1 s S1 t T1 c d first2 last2 first1 last1 : Nat) :=
  let lo := x⊠s⊘U
  let hi := up (X1⊠S1) U
  let oneLo := x⊠t⊘U ⊞ y⊠s⊘U
  let oneHi := up (X1⊠T1) U ⊞ up (Y1⊠S1) U
  let raw := x⊠d⊘U ⊞ y⊠c⊘U
  let idx := (W⊠10000 ⊞ raw ⊟ 3⊠g3⊠r⊠(r⊟1)⊘2)⊘10000
  let two := tailScore r (up g2 10000) (up (3⊠g3) 10000) rate2 eta
    (lo⊞oneLo) (hi⊞oneHi) first2 last2
  let one := tailScore r 0 (up g2 10000) rate1 eta lo hi first1 last1
  pack idx (Nat.add two (Nat.shiftLeft one 320))

def score (eta l h a b m2 m1 m0 : Nat)
    (left right : Nat → Nat → Nat → Nat → Nat → Nat → Nat) :=
  let d := (h⊟l)⊠(h⊟l)
  let g := up (d⊠b⊠(b⊟1)⊠U) (8⊠Y⊠Y)
  let cap := if l == 0 then g else up (d⊠U) (4⊠l⊠l)
  let g2 := min cap (up (g⊠m1) U)
  let g3 := min (min cap g) (up (up (g⊠m2) U ⊠ (b⊟2)⊠h) (3⊠Y))
  let rate2 := if b < 2 then 0 else up (up (m1⊠h) Y ⊠ (Y⊞max a 1⊠h)) Y
  let rate1 := up (m0⊠h) Y
  let eval := fun (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat) =>
    f (b⊟a) g2 g3 rate2 rate1 eta
  Nat.add (eval left) (Nat.shiftLeft (eval right) 704)
"""


def check(rows,middle):
    def args(xs):
        return " ".join(map(str,xs))

    def endpoint(inputs):
        return "(fun r s t u v e => endpoint r s t u v e " + args(inputs) + ")"

    prefix = HEADER+SOURCE
    tests = []
    for i,row in enumerate(rows):
        limits = args(row[:7])
        left = endpoint(row[7:21])
        right = endpoint(row[32:46])
        expected = sum(x << (64*j) for j,x in enumerate(row[21:32]+row[46:]))
        expr = f"score {71 if middle else 50} {limits} {left} {right}"
        tests.append(f"(Nat.beq ({expr}) {hex(expected)})")
    for n in (0,len(rows)//2,len(rows)):
        term = "true"
        for t in reversed(tests[:n]):
            term = f"(Bool.and {t} {term})"
        print("range pairs",n,"ms",profile(prefix+f"theorem allOK : {term} = true := by decide +kernel\n"),flush=True)

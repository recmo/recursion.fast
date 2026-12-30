"""Exact directed products of packed columns for RadiusBatch.md."""
from radius_batch import BITS, DIAGONAL, LANES, ONES, PLACES, position
from radius_join_kernel import SOURCE, UNIT, checksum
from radius_kernel import HEADER, profile

OFFSET = BITS*position(LANES-1)
MIRROR = sum((1 << OFFSET)//p for p in PLACES)
PREC = 144
RECIP = ((1 << PREC)+UNIT-1)//UNIT
LOW = (1 << (BITS-PREC))-1


def product(x,y,bias):
    diagonal = (x*y) & (DIAGONAL*((1 << PREC)-1))
    aligned = ((diagonal*MIRROR) >> OFFSET) & (ONES*((1 << PREC)-1))
    return (((aligned+bias*ONES)*RECIP) >> PREC) & (ONES*LOW)


def benchmark(steps,count=6,*,power_only=False):
    extra = "" if power_only else " + b.sum.x + b.sum.y + b.weighted.x + b.weighted.y"
    code = SOURCE.replace("@SUM@",extra)
    code = code.replace("Nat.sub 100000000000 y",f"Nat.sub {hex(UNIT*ONES)} y")
    code = code.replace("Nat.div (Nat.add (Nat.mul x y) bias) 100000000000","prodColumn x y bias")
    source = HEADER+f"""
def prodColumn (x y bias : Nat) :=
  let d := Nat.land (Nat.mul x y) {hex(DIAGONAL*((1<<PREC)-1))}
  let a := Nat.land (Nat.shiftRight (Nat.mul d {hex(MIRROR)}) {OFFSET}) {hex(ONES*((1<<PREC)-1))}
  let n := Nat.add a (Nat.mul bias {hex(ONES)})
  Nat.land (Nat.shiftRight (Nat.mul n {RECIP}) {PREC}) {hex(ONES*LOW)}
"""+code
    for j in range(count):
        ys = [(j*LANES+i+40)*10**6 for i in range(LANES)]
        packed = sum(y*p for y,p in zip(ys,PLACES))
        expected = sum(checksum(steps,y,bias,power_only)*p for bias in (0,UNIT-1)
                       for y,p in zip(ys,PLACES))
        source += f"theorem step{j} : both {steps} {hex(packed)} = {hex(expected)} := by decide +kernel\n"
    return profile(source)


if __name__ == "__main__":
    for power_only in (True,False):
        for n in (0,6,12):
            print("powers" if power_only else "full",n,"doublings, ms for 96 endpoints",
                  benchmark(n,power_only=power_only),flush=True)

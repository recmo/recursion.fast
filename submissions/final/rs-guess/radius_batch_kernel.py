"""Generate kernel checks for the packed sign test in RadiusBatch.md."""
from radius_batch import DIAGONAL, D, GUARDS, LANES, ONES, PLACES, SIGN
from radius_kernel import HEADER, profile


def add(xs):
    if not xs:
        return "0"
    if len(xs)==1:
        return xs[0]
    mid = len(xs)//2
    return f"(Nat.add {add(xs[:mid])} {add(xs[mid:])})"


def preamble():
    return HEADER+f"""
def ones : Nat := {hex(ONES)}
def guards : Nat := {hex(GUARDS)}
def signs : Nat := {hex(SIGN*DIAGONAL)}

def relu (x : Nat) :=
  let v := Nat.land x guards
  Nat.land x (Nat.sub v (Nat.shiftRight v 60))

def debit (a b weight : Nat) :=
  let pos := relu a
  let q := Nat.add pos (relu (Nat.sub b pos))
  Nat.mul weight (Nat.mul q q)
"""


def real_source(form,rows):
    """Check all signs, with the scalar feature table supplied as literals."""
    assert len(rows)==LANES
    form.check(rows)
    source = preamble()
    for i,(k,col) in enumerate(zip(form.shifts,zip(*rows),strict=True)):
        value = sum((x+k)*p for x,p in zip(col,PLACES))
        source += f"def x{i} : Nat := {hex(value)}\n"

    def dot(terms):
        return add([f"(Nat.mul {g} x{j})" for j,g in terms])

    squares = []
    for i,(hi,lo,a,b,plus,minus,price) in enumerate(form.squares):
        pos = f"(Nat.sub (Nat.add (Nat.mul {a} ones) (Nat.mul {D} x{hi})) {dot(plus)})"
        neg = f"(Nat.sub (Nat.mul {b} ones) {dot([(lo,D),*minus])})"
        source += f"def q{i} := debit {pos} {neg} {price}\n"
        squares.append(f"q{i}")
    pos = dot([(j,c) for j,c in enumerate(form.linear) if c>0])
    neg = dot([(j,-c) for j,c in enumerate(form.linear) if c<0])
    bias = SIGN-1 + D**2*form.constant
    assert bias>=0
    source += f"""
def linearPos := Nat.add (Nat.mul {bias} ones) (Nat.mul {D**2} {pos})
def linearNeg := Nat.mul {D**2} {neg}
def result := Nat.sub (Nat.mul (Nat.sub linearPos linearNeg) ones) {add(squares)}
theorem allPositive : Nat.land result signs = signs := by decide +kernel
"""
    return source


def check_real(form,rows):
    source = real_source(form,rows)
    print("Lean batch with",len(form.squares),"squares,",len(form.linear),
          "input columns,",len(source.encode()),"source bytes, ms",profile(source))


def synthetic_source(rows,n,encoded=False):
    from radius_correction_kernel import SHIFT

    def branch(z,terms,positive):
        offset = (1<<60)+SHIFT*sum(g for j,g in terms)+(-z if positive else z)*D
        left = f"(Nat.mul {offset} ones)"
        right = [f"(Nat.mul {g} (field i {j}))" for j,g in terms]
        if positive:
            left = f"(Nat.add {left} (Nat.mul {D} (Nat.add (lower i) ones)))"
        else:
            right.append(f"(Nat.mul {D} (lower i))")
        return f"(Nat.sub {left} {add(right)})"

    def expected(i,row):
        z,plus,minus = row
        def value(t):
            return sum(g*(15000000+(j+1)*307*i-SHIFT) for j,g in t)
        lo = 4000000+71*i
        q = max(0,(lo+1-z)*D-value(plus),(z-lo)*D-value(minus))
        return 784253*q*q

    source = preamble()+"""
def field (i j : Nat) := Nat.add (Nat.mul ones 15000000) (Nat.mul (Nat.add j 1) (Nat.mul 307 i))
def lower (i : Nat) := Nat.add (Nat.mul ones 4000000) (Nat.mul i 71)
"""
    if encoded:
        # Same scalar inputs shifted by K for the packed arm evaluator.
        source = f"import RadiusArms\nnamespace WordBatch{n}\nnoncomputable section\n"+preamble()+"""
def field (i j : Nat) := Nat.add (Nat.mul ones 4289967296) (Nat.mul (Nat.add j 1) (Nat.mul 307 i))
def lower (i : Nat) := Nat.add (Nat.mul ones 4298967296) (Nat.mul i 71)
"""
    terms = []
    for j,(z,p,q) in enumerate(rows):
        if encoded:
            from radius_witness import slot
            assert z%10 == 0
            word = slot([0,z//10,p,q])
            plus = f"(RadiusArms.plus {word} (Nat.add (lower i) ones) (field i))"
            minus = f"(RadiusArms.minus {word} (lower i) (field i))"
        else:
            plus,minus = branch(z,p,True),branch(z,q,False)
        source += f"def term{j} (i : Nat) := debit {plus} {minus} 784253\n"
        terms.append(f"(term{j} i)")
    starts = sum(j*p for j,p in enumerate(PLACES))
    answer = sum(expected(i,row)*PLACES[i%LANES]**2 for i in range(n*LANES) for row in rows)
    # The checksum retains only the diagonal digits of each product.
    source += f"""
def total (i : Nat) := Nat.land {add(terms)} {hex(DIAGONAL*((1<<224)-1))}
def batch (n : Nat) :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i acc =>
    Nat.add acc (total (Nat.add {hex(starts)} (Nat.mul i {hex(LANES*ONES)})))) n
theorem checkBatch : batch {n} = {hex(answer)} := by decide +kernel
"""
    return source + (f"end\nend WordBatch{n}\n" if encoded else "")


def synthetic(rows,n):
    return profile(synthetic_source(rows,n))


def word_modules():
    from radius_correction_kernel import sample
    rows = sample(0)+sample(1)
    for n in (0,32,64):
        yield f"RadiusWordBatch{n}", synthetic_source(rows,n,encoded=True)


if __name__ == "__main__":
    from statistics import median
    from radius_correction_kernel import sample
    rows = sample(0)+sample(1)
    control = median(synthetic(rows,0))
    print("control",control,"ms",flush=True)
    for n in (32,64):
        times = synthetic(rows,n)
        print(n*len(rows),"packed squares",times,(median(times)-control)*1000/(n*len(rows)*LANES),
              "us/scalar square",flush=True)

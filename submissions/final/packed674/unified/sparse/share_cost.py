"""Optional kernel-checked reduction of duplicated view resource checks.

Run after exactsizes.py on a scratch staging directory. No generated
extractor, declaration of resources, numeric limit or verifier changes.
"""
from argparse import ArgumentParser
from pathlib import Path


def replace(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"review staged source, expected one copy of {old!r}")
    return text.replace(old, new)


def cost(text):
    text = replace(text, "theorem resources (r : Bool) :", """-- Both input views change only constants in fixed-shape address tests.
private theorem lift_limit (p : XIR) (r : Bool) :
    limit (lift r p) = limit (lift true p) := by
  induction p with
  | seq _ _ h k | ite _ _ _ h k => simp only [lift,limit,h,k]
  | loopT _ _ _ _ h | loopK _ _ _ _ h => simp only [lift,limit,h]
  | _ => rfl

private theorem lift_size (p : XIR) (r : Bool) :
    sizeIR (lift r p) = sizeIR (lift true p) := by
  induction p with
  | seq _ _ h k | ite _ _ _ h k => simp only [lift,sizeIR,h,k]
  | loopT _ _ _ _ h | loopK _ _ _ _ h => simp only [lift,sizeIR,h]
  | _ => rfl

theorem cost_le_lift (p : XIR) (t : Nat) :
    Lvm.X.cost p t ≤ Lvm.X.cost (lift true p) t := by
  induction p with
  | seq _ _ h k => exact Nat.add_le_add_right (Nat.add_le_add h k) 1
  | ite _ _ _ h k => exact Nat.add_le_add_right (max_le_max h k) 1
  | loopT _ _ _ _ h | loopK _ _ _ _ h =>
    simp only [lift,Lvm.X.cost]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right h 3)) _
  | input d a => change 1 ≤ 25; decide
  | _ => exact le_rfl

private theorem transfer (p : XIR) (r : Bool)
    (h : let q := lift true p
         (limit q).valid = true ∧ (limit q).fixed ≤ 2^47 ∧
           (limit q).slope ≤ 6000 ∧ sizeIR q = 143282) :
    let q := lift r p
    (limit q).valid = true ∧ (limit q).fixed ≤ 2^47 ∧
      (limit q).slope ≤ 6000 ∧ sizeIR q = 143282 := by
  dsimp only
  rw [lift_limit p r,lift_size p r]
  exact h

theorem resources (r : Bool) :""")
    return replace(text, "  cases r <;> decide +kernel", """  exact transfer decInner4 r (by decide +kernel)""")


def budget(text):
    text = replace(text, """theorem decoder_size_exact : sizeIR decoder = 434900 := by
  have h : sizeIR selector = 10803 := by decide +kernel
  have g : sizeIR checkLength = 7 := by decide
  change sizeIR checkLength + (sizeIR selector +
    (sizeIR (lift true decInner4) + sizeIR (lift false decInner4) + 1) + 1 +
    sizeIR decInner4 + 1) + 1 = 434900
  rw [g, h, (resources true).2.2.2, (resources false).2.2.2, inner_size]

""", """private theorem seq_exact {p q : XIR} {n m : Nat}
    (hp : sizeIR p = n) (hq : sizeIR q = m) : sizeIR (.seq p q) = n + m + 1 := by
  simp only [sizeIR,hp,hq]

private theorem branch_exact {p q : XIR} {n m : Nat}
    (hp : sizeIR p = n) (hq : sizeIR q = m) : sizeIR (.ite 80 p q) = n + m + 1 := by
  simp only [sizeIR,hp,hq]

theorem decoder_size_exact : sizeIR decoder = 434900 := by
  have h : sizeIR selector = 10803 := by decide +kernel
  have g : sizeIR checkLength = 7 := by decide
  exact seq_exact g (branch_exact (seq_exact h (branch_exact
    (resources true).2.2.2 (resources false).2.2.2)) inner_size)

""")
    text = replace(text, """  have h : (limit decInner4).valid = true ∧ (limit decInner4).fixed ≤ 2^47 ∧
      (limit decInner4).slope ≤ 6000 := by decide +kernel
  exact (limit_ok _ h.1 t).trans (Nat.add_le_add h.2.1 (Nat.mul_le_mul_right _ h.2.2))""",
    """  exact (cost_le_lift decInner4 t).trans (upper true t)

private theorem decoder_bound (t a b c d e : Nat) (ha : a ≤ 11000)
    (hb : b ≤ 2^47 + 6000*t) (hc : c ≤ 2^47 + 6000*t)
    (hd : d ≤ 2^47 + 6000*t) (he : e ≤ 20) :
    e + (max (a + (max b c + 1) + 1) d + 1) + 1 ≤
      2^48 - 2^36 - 1000 + 8000*t := by omega""")
    return replace(text, """    simp only [decoder,projections,Lvm.X.cost]
    omega""", """    exact decoder_bound t _ _ _ _ _ a b c d e""")


def combined(text):
    return replace(text, """theorem combined_size : sizeIR combined = 560651 := by
  have old := JointInner.View.decoder_size_exact
  have guard : sizeIR checkLength = 7 := by decide
  simp [combined,sizeIR,old,guard,size.1]

theorem program_words :
    (machine terminal).body.size = sizeIR terminal + 560735 := by
  simp only [machine,toProg,size_compile,program,sizeIR,combined_size]
  have h : blkSteps initPs.length + sizeIR parseFinalIR + sizeIR wIR = 80 := by decide +kernel
  omega

""", """private theorem comb_exact (g u v : XIR) (hg : sizeIR g = 7)
    (hu : sizeIR u = 125742) (hv : sizeIR v = 434900) :
    sizeIR (.seq g (.ite 80 u v)) = 560651 := by
  simp only [sizeIR,hg,hu,hv]

theorem combined_size : sizeIR combined = 560651 :=
  comb_exact checkLength decoder JointInner.View.decoder (by decide)
    size.1 JointInner.View.decoder_size_exact

private theorem program_count (inner : XIR) (hinner : sizeIR inner = 560651) :
    (toProg XB.mem6B mpwX (program terminal inner)).body.size = sizeIR terminal + 560735 := by
  simp only [toProg,size_compile,program,sizeIR,hinner]
  have h : blkSteps initPs.length + sizeIR parseFinalIR + sizeIR wIR = 80 := by decide +kernel
  omega

theorem program_words :
    (machine terminal).body.size = sizeIR terminal + 560735 :=
  program_count terminal combined combined_size

""")

def stage(root):
    changes = {}
    for module, transform in [("JointXCost", cost), ("JointXBudget", budget),
                              ("UnifiedCombined", combined)]:
        path = root / "lean" / f"{module}.lean"
        changes[path] = transform(path.read_text())
    for path, source in changes.items():
        path.write_text(source)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path)
    stage(parser.parse_args().stage)

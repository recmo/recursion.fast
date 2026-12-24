#!/usr/bin/env python3
"""Stage a certified seven-variable opening evaluation into DIR/lean.

Usage: python3 -B fast_open.py DIR/lean, before bundling PackedBEEPExpand.
A full evaluation takes 127 quadratic-field products instead of 255. Short
coefficient arrays retain the original zipped evaluation. The proof covers
all coefficient arrays, all factor arrays and all offsets.
"""
import argparse
from pathlib import Path


DEFS = """\
-- The 28 row points are in the base field. Check the actual factor here.
@[inline] def basisMul (f a : FE2) : FE2 :=
  if f.im = 0 then a.mulK f.re else f * a

-- Each high half is the corresponding low basis multiplied by one factor.
def evalTree (fs : Array FE2) (skip : Nat) (poly : Array FE2) : Nat → Nat → Nat → FE2
  | 0, j, _ => poly[j]!
  | n+1, j, width =>
    let half := width / 2
    evalTree fs skip poly n j half + basisMul fs[skip+n]! (evalTree fs skip poly n (j+half) half)

def evaluate7 (fs : Array FE2) (skip : Nat) (poly : Array FE2) : FE2 :=
  if 128 ≤ poly.size then evalTree fs skip poly 7 0 128 else evaluate7Slow fs skip poly

"""

PROOF = """\
private theorem basisMul_eq (f a : FE2) : basisMul f a = f * a := by
  unfold basisMul
  split
  · next h =>
      have hf : f = FE2.ofK f.re := by cases f; simp_all [FE2.ofK]
      apply FE2.toE2_injective
      rw [FE2.toE2_mulK,FE2.fe2_mul_eq,congrArg FE2.toE2 hf,FE2.toE2_ofK,mul_comm]
  · rfl

private theorem tree_eq (fs : Array FE2) (skip n : Nat) (poly : Array FE2) (j : Nat) :
    (expand fs skip n).size = 2^n ∧
    (evalTree fs skip poly n j (2^n)).toE2 =
      ∑ i ∈ Finset.range (2^n), (expand fs skip n)[i]!.toE2 * poly[j+i]!.toE2 := by
  induction n generalizing j with
  | zero => simp [evalTree,expand]
  | succ n ih =>
    let xs := expand fs skip n
    let f := fs[skip+n]!
    have step : expand fs skip (n+1) = stretch xs f xs.size := by
      simp only [expand,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,xs,f]
    obtain ⟨len,lo,hi⟩ := stretch_read xs f xs.size le_rfl
    have hx : xs.size = 2^n := (ih j).1
    rw [step,len,pow_succ,mul_two]
    refine ⟨by rw [hx],?_⟩
    rw [evalTree,show (2^n+2^n) / 2 = 2^n by omega,basisMul_eq,FE2.toE2_add,
      FE2.fe2_mul_eq,(ih j).2,(ih (j+2^n)).2,Finset.sum_range_add,Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i h => ?_
      rw [lo i (by rw [hx];exact Finset.mem_range.mp h)]
    · refine Finset.sum_congr rfl fun i h => ?_
      have hhi : (stretch xs f xs.size)[2^n+i]! = xs[i]! * f := by
        rw [← hx]; exact hi i (by rw [hx]; exact Finset.mem_range.mp h)
      rw [hhi,FE2.fe2_mul_eq,Nat.add_assoc]
      dsimp only [xs,f]
      rw [mul_left_comm,← mul_assoc]

private theorem evaluate7_eq (fs : Array FE2) (skip : Nat) (poly : Array FE2) :
    evaluate7 fs skip poly = evaluate7Slow fs skip poly := by
  unfold evaluate7
  split
  · next hp =>
      apply FE2.toE2_injective
      obtain ⟨len,h⟩ := tree_eq fs skip 7 poly 0
      rw [show (2:Nat)^7 = 128 by rfl] at h len
      rw [h,evaluateSlow_eq,zip_sum (· * ·) FE2.toE2 FE2.fe2_mul_eq _ _ 0 (by rw [Array.length_toList,len]; exact hp)]
      rw [FE2.toE2_zero,zero_add,Array.length_toList,len]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Array.getElem!_toList]
  · rfl

"""


def once(text, anchor, new):
    if text.count(anchor) != 1:
        raise ValueError(f"Expected one occurrence of {anchor!r}")
    return text.replace(anchor, new)


def stage(lean):
    core = lean / "PackedBundle0301.lean"
    lemmas = lean / "PackedBEEPExpand.lean"
    source = once(core.read_text(), "def evaluate7 (fs", "def evaluate7Slow (fs")
    source = once(source, "def overflow (fs", DEFS + "def overflow (fs")
    start = "theorem evaluate_eq (fs"
    end = "  evalN_eq 7 fs skip poly"
    proof = lemmas.read_text()
    original = proof[proof.index(start):proof.index(end) + len(end)]
    slow = original.replace("evaluate_eq", "evaluateSlow_eq").replace("evaluate7", "evaluate7Slow")
    replacement = once(original, end, "  by rw [evaluate7_eq,evaluateSlow_eq]")
    proof = once(proof, original, "private " + slow + "\n\n" + PROOF + replacement)
    core.write_text(source)
    lemmas.write_text(proof)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", type=Path)
    stage(parser.parse_args().lean)

#!/usr/bin/env python3
"""Specialize the eight-byte parser before bundling the Packed modules.

Run python3 -B fast_word.py DIR/lean. Every other width keeps the original
generic loop. The specialization uses UInt64 arithmetic with a proof that
the corresponding natural number is in range, for arbitrary input arrays
and offsets. Literal exponents avoid depending on compiler inlining.
"""
import argparse
from pathlib import Path


PARSER = """\
-- Expose each constant exponent to the compiler, including the 56-bit lane.
-- Keep the generic loop for all other widths, including five-byte draws.
private def eight (g : Nat → UInt64) := 0 + g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7

private theorem eightEq (f g : Nat → Nat) :
    eight (fun j => UInt64.ofNat (f j) * UInt64.ofNat (g j)) =
      UInt64.ofNat ((List.range' 0 8).foldl (fun x j => x + f j * g j) 0) := by
  change _ = UInt64.ofNat ([0,1,2,3,4,5,6,7].foldl (fun x j => x + f j * g j) 0)
  simp only [eight,List.foldl_cons,List.foldl_nil,UInt64.ofNat_add,UInt64.ofNat_mul]
  rfl

private theorem auxFold (a : ByteArray) (i n : Nat) :
    littleLoop a i n = (List.range' 0 n).foldl (fun x j => x+a[i+j]!.toNat*256^j) 0 := by
  simp only [littleLoop,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl,pure_bind,Std.Legacy.Range.size,Nat.sub_zero,
    Nat.add_sub_cancel,Nat.div_one]
  rfl

private theorem loopSucc (b : ByteArray) (i n : Nat) :
    littleLoop b i (n+1) = littleLoop b i n + b[i+n]!.toNat * 256^n := by
  rw [auxFold,auxFold,List.range'_concat,List.foldl_append]
  simp

private theorem loopBound (b : ByteArray) (i n : Nat) : littleLoop b i n < 256^n := by
  induction n with
  | zero => simp [auxFold]
  | succ n ih =>
    rw [loopSucc,pow_succ]
    have hb := UInt8.toNat_lt b[i+n]!
    have h := Nat.mul_le_mul_right (256^n) (show b[i+n]!.toNat ≤ 255 by omega)
    omega

private def word8 (a : ByteArray) (i : Nat) : UInt64 :=
  0 +
  UInt64.ofNat a[i+0]!.toNat * UInt64.ofNat (256^0) +
  UInt64.ofNat a[i+1]!.toNat * UInt64.ofNat (256^1) +
  UInt64.ofNat a[i+2]!.toNat * UInt64.ofNat (256^2) +
  UInt64.ofNat a[i+3]!.toNat * UInt64.ofNat (256^3) +
  UInt64.ofNat a[i+4]!.toNat * UInt64.ofNat (256^4) +
  UInt64.ofNat a[i+5]!.toNat * UInt64.ofNat (256^5) +
  UInt64.ofNat a[i+6]!.toNat * UInt64.ofNat (256^6) +
  UInt64.ofNat a[i+7]!.toNat * UInt64.ofNat (256^7)

private def read8 (a : ByteArray) (i : Nat) := (word8 a i).toNat

private theorem word8_eq (a : ByteArray) (i : Nat) :
    word8 a i = UInt64.ofNat (littleLoop a i 8) :=
  (eightEq (fun j => a[i+j]!.toNat) (fun j => 256^j)).trans
    (congrArg UInt64.ofNat (auxFold a i 8).symm)

private theorem read8_eq (a : ByteArray) (i : Nat) : read8 a i = littleLoop a i 8 := by
  rw [read8,word8_eq,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by exact loopBound a i 8)]

def little (a : ByteArray) (i n : Nat) := if n = 8 then read8 a i else littleLoop a i n

theorem little_loop (a : ByteArray) (i n : Nat) : little a i n = littleLoop a i n := by
  unfold little
  split
  · subst n
    exact read8_eq a i
  · rfl

"""


def once(text, anchor, new):
    if text.count(anchor) != 1:
        raise ValueError(f"Expected one occurrence of {anchor!r}")
    return text.replace(anchor, new)


def stage(lean):
    core = lean / "PackedBundle0301.lean"
    source = once(core.read_text(), "def little (a :", "def littleLoop (a :")
    files = {core: once(source, "def positions (l :", PARSER + "def positions (l :")}
    for name in ("PackedBundle0316", "PackedBundle0318", "PackedDigits", "PackedBundle0333"):
        path = lean / (name + ".lean")
        prefix = "Layer." if name == "PackedBundle0333" else ""
        old = f"simp only [{prefix}little,"
        new = f"simp only [{prefix}little_loop,{prefix}littleLoop,"
        files[path] = once(path.read_text(), old, new)
    for path, text in files.items():
        path.write_text(text)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", type=Path)
    stage(parser.parse_args().lean)

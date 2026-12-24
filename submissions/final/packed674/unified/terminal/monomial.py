"""Generate a standalone monomial replay check from the dense terminal reader."""
from pathlib import Path

here = Path(__file__).resolve().parent
overlay = here.parents[1] / "overlay"


def section(module, start, stop):
    text = (overlay / f"Packed{module}.lean").read_text()
    i = text.index("def " + start)
    return text[i:text.index(stop, i)]


check = (here.parent / "CheckEquation.lean").read_text()
imports, body = check.split("def equation ", 1)
print(imports)
print("""
namespace Packed674.Monomial
open Packed674.Wire

local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

-- The final four coefficients are real overflow terms. Include them in Horner.
def eval132 (x : FK) (poly : Array FE2) : FE2 :=
  poly.foldr (fun a y => a + y.mulK x) 0

-- Bit j of the coefficient index contributes z^(2^j).
def factors (z : FE2) : Array FE2 := Id.run do
  let mut w := z
  let mut fs := #[]
  for _ in [:16] do
    fs := fs.push w
    w := w.sq
  return fs
""")
print(section("Row", "restore ", "end Packed674"))
print(section("Equations", "Term.final ", "structure Equation").replace("Term.final", "finalTerm"))
print(section("Transcript", "readRow ", "def parse ").replace("term.final", "finalTerm term"))
print(section("Front", "finishFactored ", "def afterSeed ").replace("Wire.opening", "opening"))
print("end Packed674.Monomial")
print("def equation " + body.replace("Front.finishFactored", "Monomial.finishFactored"))

import Project76
import CaptureLog76

namespace Trial.Entry.Capture
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB Lvm6.Balanced
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 20000

def base76 := 152555

-- All six blocks have the original widths. The compressed stack
-- translates every subset address by the same amount.
def moved76 (a : Nat) := 393216 + base76 + (a - accStart)

def emitWord (out : Array Bridge.Term) (addr : Nat) (w : FE2) :=
  (out.push (2*addr,w)).push (2*addr+1,w * FE2.ofK FK.x)

def emitPair (out : Array Bridge.Term) (addr : Nat) (w : FE2) :=
  emitWord (emitWord out addr w) (addr+1) (w*yUnit)

def linkTerms (l : Link) (rho : FE2) : Array Bridge.Term := Id.run do
  let mut terms := #[]
  let mut delta : FE2 := 1
  let mut scale := rho
  for b in blocks do
    scale := scale*rho
    let mut coeff : Array FE2 := #[1]
    for j in [b.offset:b.offset+b.width] do
      let u := l.point.getD j 0
      let w := if j < 15 then some (l.weights.getD j 0)
               else if 23 ≤ j ∧ j < 38 then some (l.weights.getD (j-8) 0) else none
      let c := (1+u)*w.getD 1
      let d := match w with | some t => t+u | none => (1:FE2)
      delta := delta*c
      coeff := coeff.map (· * c) ++ coeff.map (· * d)
    for m in [1:b.addr.size] do
      terms := emitPair terms (moved76 b.addr[m]!) (scale*coeff[m]!)
  terms := emitPair terms (moved76 (accStart+88)) (rho*delta)
  for i in [:4] do
    scale := scale*rho
    terms := emitWord terms (cell i 2487) scale
  return terms

def withLink (rest : Project) : Project := fun r eq =>
  rest r eq + Bridge.project eq (linkTerms r.link r.rho).toList

theorem withLink_eq (rest : Project) (r : Result) (eq : Equation) :
    (withLink rest r eq).toE2 = (rest r eq).toE2 +
      Bridge.dense eq (linkTerms r.link r.rho).toList := by
  rw [withLink,FE2.toE2_add,Bridge.project_eq]

theorem link_slots {a : Nat} (lo : accStart ≤ a) (hi : a + 1 < accStart + 2038)
    {j : Nat} (hj : j < 4) :
    ∃ i, Bridge.route ((2*moved76 a+j)/4) = some i := by
  unfold Bridge.route Bridge.rank moved76 base76
  unfold accStart at *
  split_ifs <;> first | omega | simp

end Trial.Entry.Capture

import PackedBEEPDrawHistory
import PackedBEEPNextMessage

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset
open PackedTable Table
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section

def earlyPolyAt (k l : Fin 3) (x : Position l → Word) : DrawPoly := fun pre t =>
  polynomial k (interleaved l (Chain.messageAt l x pre t)) (highE (highFour (highAt t l)))

def terminalPolyAt : DrawPoly := fun _ t => terminalPoly (terminalAt t)

def drawPlan (u : Assignment keys) (extra : Extras) : Fin 3 → Dispatch :=
  ![drawTest 0 (coordinates u 0) extra (earlyPolyAt 0 1 (coordinates u 1)),
    drawTest 1 (coordinates u 1) extra (earlyPolyAt 1 2 (coordinates u 2)),
    drawTest 2 (coordinates u 2) extra terminalPolyAt]

variable {L t pre tail : Log} {m : Nat} {s : Digest} {v π : Proof} {q : ByteArray}
    {k l : Fin 3} {c : Wire.Cursor} {j : Fin L.length} {st z : Wire.State} {e : Early}

attribute [local irreducible] polynomial interleaved highE highFour rowsBefore select
theorem Trail.earlyPolyAt (h : Trail L v t m s) (clean : ¬FullBad L) (hi : seedIndex l+30 < m)
    {r : ByteArray} (seed : e.Seeds L k l st z c r)
    {root : Digest} {poly : Array FE2} (auth : Auth L k root e.block poly e.rows e.request)
    (a : At L v (seedIndex l+30) e.request.cursor.st)
    (b : At L v (seedIndex l+30+1) e.request.state)
    (entry : RootEntry (tree l) L z.1.1 j)
    {reader : Nat} (cut : reader = j.val+1)
    (x : Position l → Word) (eq : L = pre ++ tail) (hist : History pre q t) :
    Chain.earlyPolyAt k l x pre t =
      e.result k l (BEEP.select x (rowsBefore L l reader z.1.1) z.1.2.toList) := by
  have high := h.highAt clean hi.le seed a eq hist
  have samples := h.after_seed clean hi seed auth a b
  obtain ⟨_,_,_,_,run,_⟩ := seed
  have msg := h.messageAt clean hi.le run a eq hist entry cut x samples
  rw [Chain.earlyPolyAt,msg,high]
  rfl

end
end Packed674.Machine.Chain

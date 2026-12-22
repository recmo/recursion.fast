import PackedBEEPFourAt
import PackedBEEPPacketDraw
import PackedHistoryWeight

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset Wire
open PackedTable Table Chain
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section

structure MixInput where
  proj : PolyWeight
  y : E2
  samples : List Packed674.Sample
  high : Array FE2

def mixInput (u : Assignment keys) (k l : Fin 3) (prior : Log → Weight × E2) (t : Log) (q : ByteArray) :
    MixInput :=
  let f := fourAt t k
  ⟨f.project (prior t).1,f.eval (prior t).2,
    f.d.out ++ (rowsAt k (coordinates u k) q t).toList,highFour (highAt t l)⟩

def exactInput (e : Early) (W : Weight) : MixInput :=
  ⟨BEEP.projected e.block W,e.y.toE2,e.samples,e.tail⟩

def MixInput.step (a : MixInput) (k l : Fin 3) (r : E2) : Weight × E2 :=
  let n := Basis.bits l
  (transfer (lowRecode 4 n (2^(4+n))) a.proj r a.samples,
    a.y + r * (batchPoly (valueTerm (Basis.bits k) a.high) a.samples).eval r)

def nextWeightAt (u : Assignment keys) (k l : Fin 3) (prior : Log → Weight × E2) (t : Log) :=
  (mixInput u k l prior t (queryAt t (mixIndex l))).step k l (Wire.fieldOf (digestAt t (mixIndex l)))

def middleWeightAt (u : Assignment keys) := nextWeightAt u 0 1 firstWeightAt
def lastWeightAt (u : Assignment keys) := nextWeightAt u 1 2 (middleWeightAt u)

def priceSwitch (price : Nat) (bad : Finset (Fin 1 → E2)) : Test :=
  if h : bad.card * 2^128 ≤ price * (2^128)^1 then Test.fields price bad h else Test.skip

theorem priceSwitch_eq (price : Nat) (bad : Finset (Fin 1 → E2))
    (h : bad.card * 2^128 ≤ price * (2^128)^1) :
    priceSwitch price bad = Test.fields price bad h := by rw [priceSwitch,dite_eq_left h]

def switchTest (k : Fin 3) (a : MixInput) (P : E2[X]) : Test :=
  let bad := switchEvent (a.proj P - a.y) P a.samples
  priceSwitch (9+(tree k).draws) bad

def laterMix (u : Assignment keys) (k l : Fin 3) (prior : Log → Weight × E2) : Dispatch :=
  fun pre q t => switchTest k (mixInput u k l prior t q) (earlyPolyAt k l (coordinates u l) pre t)

variable {L t : Log} {k l : Fin 3} {st z : Wire.State} {c w : Cursor} {e : Early}

theorem exactInput_step (run : EarlyRun L k st z c w e) (l : Fin 3) (W : Weight) :
    (exactInput e W).step k l e.r.toE2 =
      (transmit (Basis.bits l) W e.block e.r e.samples,z.2.1.toE2) := by
  refine Prod.ext rfl ?_
  rw [run.target]
  exact (mix_read (Basis.bits k) e.r e.tail e.samples (e.y,st.2.2.2.2.1,e.r) (fun _ _ => 0)).1.symm

theorem switchTest_exact (run : EarlyRun L k st z c w e) (l : Fin 3) (T : Tup E2 4) (W : Weight) :
    switchTest k (exactInput e W) (e.result k l T) =
      Test.fields (9+(tree k).draws) (e.event k l T W) (run.price l T W) := by
  exact priceSwitch_eq _ _ (run.price l T W)

end
end Packed674.Machine

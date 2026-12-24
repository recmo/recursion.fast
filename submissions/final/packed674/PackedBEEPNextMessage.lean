import PackedBEEPFrozen

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Recovery Layer
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section

variable {L t pre tail : Log} {m p : Nat} {s : Digest} {v : Proof} {q : ByteArray}
    {k l : Fin 3} {initial : Digest × Array Packed674.Sample} {c u : Wire.Cursor}
    {j : Fin L.length} {root : Digest} {b : Block} {st z : Wire.State} {e : Early}

def highAt (t : Log) (l : Fin 3) := (queryAt t (seedIndex l)).extract 32 96

theorem Trail.highAt (h : Trail L v t m s) (clean : ¬FullBad L) (hi : seedIndex l+30 ≤ m)
    {r : ByteArray} (seed : e.Seeds L k l st z c r)
    (a : At L v (seedIndex l+30) e.request.cursor.st)
    (eq : L = pre ++ tail) (hist : History pre q t) :
    Chain.highAt t l = e.high := by
  obtain ⟨i,w,fold,read,run,_⟩ := seed
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,empty,_⟩ := fold.layout
  obtain ⟨_,_,sz,hw⟩ := Wire.take_ok read
  have pen : w.pending = e.high := by rw [hw]; exact (congrArg (· ++ e.high) empty).trans ByteArray.empty_append
  have size : (digestBytes w.st).size = 32 := w.st.size_toArray
  rw [Chain.highAt,h.seed_query clean hi run a eq hist,Wire.seedQuery,
    ByteArray.extract_append_right_exact _ _ _ _ size.le,size,pen]
  change ((e.high ++ _) ++ _).extract 0 64 = _
  rw [ByteArray.extract_append_left_exact _ _ _ _ (by rw [ByteArray.size_append]; omega),
    ByteArray.extract_append_left_exact _ _ _ _ sz.ge,← sz,ByteArray.extract_zero_size]

def messageAt (k : Fin 3) (x : Position k → Word) (pre t : Log) : Tup E2 4 :=
  BEEP.select x (dataAt pre t k) (samplesAt t (seedIndex k)).toList

attribute [local irreducible] BEEP.select rowsBefore samplesAt dataAt
theorem Trail.messageAt (h : Trail L v t m s) (clean : ¬FullBad L) (hi : seedIndex k+30 ≤ m)
    (seed : Seeded L k initial c u) (a : At L v (seedIndex k+30) u.st)
    (eq : L = pre ++ tail) (hist : History pre q t) (entry : RootEntry (tree k) L initial.1 j)
    {r : Nat} (cut : r = j.val+1)
    (x : Position k → Word) (samples : Chain.samplesAt t (seedIndex k) = initial.2) :
    Chain.messageAt k x pre t = BEEP.select x (rowsBefore L k r initial.1) initial.2.toList := by
  rw [Chain.messageAt,h.dataAt clean hi seed a eq hist entry cut,samples]

end
end Packed674.Machine.Chain

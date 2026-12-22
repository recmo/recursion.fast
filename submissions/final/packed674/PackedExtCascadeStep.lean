import PackedExtCascadeTask
namespace Packed674.Machine.Cascade
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 5000

variable {c : Digest} {π : Proof} {L : Log}


set_option autoImplicit false
set_option maxHeartbeats 550000

open RowFold
variable {k : Fin 3} {r u : Reader c π L} {e : BEEP.Execution} {d : BEEP.Inputs}
    {v : Wire.State} {b : BEEP.Block} {W : BEEP.Weight} {P : E2[X]} {req : BEEP.Request}

def body (k : Fin 3) := XIR.seq (stageInputs k) (.seq (rebuild k) (decodeLayer k))
def nextLayer (k : Fin 3) := XIR.seq (DomainLog.scan k.val) (body k)

theorem Task.after_build {s t : St} {p : Array FE2} (task : Task k u d v b W P req)
    (settled : BEEP.Settled L k v b W P req) (a : Loaded k r e u v.1.1 p s.M)
    (inv : X.Inv t.M) (sz : t.M.size = s.M.size) (tb : Tables k b.challenges P t.M)
    (fr : ∀ z, regs ≤ z → (z < RowFold.coeffBase ∨ 2^33+2^30 ≤ z) → rd t.M z = rd s.M z) :
    let w := semXIR (crTape c π L) (decodeLayer k) t
    BEEP.Obtained d k v b W w ∧ Carry k.val k.val r e w.M := by
  have far : 2^33+2^30 ≤ XB.mem6B := by decide
  have st := a.staged.keep sz fun z hr ha => fr z hr (by omega)
  have f : InitFrame s.M t.M := fun z hl hu =>
    fr z (le_trans (by decide) hl) (.inl (lt_of_lt_of_le hu (by decide)))
  have carry : Carry k.val k.val r e t.M := a.carry.keep le_rfl le_rfl sz fun z hz => by
    obtain ⟨hr,ha,_⟩ := hz.bounds k.isLt.le k.isLt.le
    exact fr z hr (by omega)
  obtain ⟨got,frame⟩ := task settled t inv st (fun j => (f.points k j).trans (a.points j)) tb
  exact ⟨got,carry.retain (size_sem ..) frame⟩

theorem last {j : Fin L.length} (bytes : RootBytes 2 π e.b.1.1) (high : HighBytes 2 π e.poly)
    (entry : RootEntry (tree 2) L e.b.1.1 j) (bound : j.val < r.cutoff)
    (task : Task 2 (prefixReader r j entry.successor) d e.b e.last W (BEEP.terminalPoly e.poly) e.request)
    (settled : BEEP.Settled L 2 e.b e.last W (BEEP.terminalPoly e.poly) e.request)
    (s : St) (inv : X.Inv s.M) (a : Start 2 r e s.M) :
    let t := semXIR (crTape c π L) (body 2) s
    BEEP.Obtained d 2 e.b e.last W t ∧ Carry 2 2 r e t.M := by
  let I := crTape c π L
  let x := semXIR I (stageInputs 2) s
  let y := semXIR I (build 2) x
  obtain ⟨ix,loaded,_⟩ := read_layer bytes high entry bound s inv a
  obtain ⟨iy,tb,fr⟩ := rebuild_last e I x ix loaded.carry.mem loaded.carry.last loaded.high
  have h := task.after_build (s := x) (t := y) settled loaded iy (size_sem ..) tb
    (fun z hz h => fr z hz (by omega))
  exact h

theorem early {l : Fin 3} (next : k.val+1 = l.val) (block : BEEP.Early)
    (T : Tup E2 4) {j : Fin L.length} (bytes : RootBytes k π v.1.1)
    (high : HighBytes k π block.tail) (entry : RootEntry (tree k) L v.1.1 j) (bound : j.val < r.cutoff)
    (ch : ∀ M, Carry k.val k.val r e M → Challenges k block.block.challenges M)
    (task : Task k (prefixReader r j entry.successor) d v block.block W (block.result k l T) block.request)
    (settled : BEEP.Settled L k v block.block W (block.result k l T) block.request)
    (s : St) (inv : X.Inv s.M) (a : Carry l.val l.val r e s.M)
    (deg : DegLE (Recovery.degree l) T) (atMem : DecodedAt l T s.M) (hp : π.size < 2^64) :
    let t := semXIR (crTape c π L) (nextLayer k) s
    BEEP.Obtained d k v block.block W t ∧ Carry k.val k.val r e t.M := by
  let I := crTape c π L
  let x := semXIR I (DomainLog.scan k.val) s
  let y := semXIR I (stageInputs k) x
  let z := semXIR I (.seq (lower l) (build k)) y
  have arr : Carry (k.val+1) (k.val+1) r e s.M := by rw [next]; exact a
  obtain ⟨ix,st,fx⟩ := scan_layer k s inv hp arr
  obtain ⟨iy,loaded,fy⟩ := read_layer bytes high entry bound x ix st
  obtain ⟨iz,tb,fr⟩ := rebuild_after_lower k l next block T I y iy loaded.carry.mem deg
    (fy.decoded (fx.decoded atMem)) (ch _ loaded.carry) loaded.high
  have hr : rebuild k = .seq (lower l) (build k) := by
    fin_cases k <;> fin_cases l <;> first | rfl | (revert next; decide)
  simp only [nextLayer,body,semXIR_seq,hr]
  exact task.after_build (s := y) (t := z) settled loaded iz (size_sem ..) tb fr

end
end Packed674.Machine.Cascade

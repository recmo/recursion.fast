import TerminalPlacement
import TerminalHeader

namespace Packed674.Unified.Terminal.Placement
open RecursionFast LeanVM.Parameters Lvm Lvm.QSig Lvm6 Lvm6.X Lvm6.Tower32
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Out
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

/-- Virtual y offsets after packing the non-committed inputs by lane width.
    The public inputs are supplied by the BEEP header. -/
def trY := 2^20
def sigY := trY + 65536
def pubY := sigY + 2048
def xsY := pubY + 1024
def ysY := xsY + 17*512
def mdY := ysY + 4*512
def oneY := mdY + 4

def regions : List Lvm.Typed.YReg :=
  [⟨0,20,.com⟩, ⟨trY,16,.sflat⟩, ⟨sigY,11,.sigma⟩, ⟨pubY,10,.pub⟩] ++
    (List.range 21).map (fun i => ⟨xsY + 512*i,9,.ks⟩) ++
    (List.range 4).map (fun i => ⟨mdY+i,0,.ks⟩) ++ [⟨oneY,0,.one⟩]

open Lvm6.Node.Dep in
def inputs : List Lvm.Typed.DReg :=
  [⟨.K, sbC, 65536, [trY], 1, []⟩,
   ⟨.K, pbC, 1024, [pubY], 1, []⟩,
   ⟨.K, sgC, 2048, [sigY], 1, []⟩,
   ⟨.K, xsC, 17*512, [xsY], 17, (List.range 17).map (fun i => xsY+512*i)⟩,
   ⟨.K, ysC, 4*512, [ysY], 4, (List.range 4).map (fun i => ysY+512*i)⟩,
   ⟨.K, mdC, 4, [mdY], 4, (List.range 4).map (fun i => mdY+i)⟩]

def aligned (lay : Lvm.Typed.Lay) : Bool :=
  lay.yregs == regions && lay.one == oneY && lay.inp.take 6 == inputs

/-- The selected 449 active rows start at position 60 of each lane.
    The unused entries in the windows do not alias neighbouring rows. -/
def window (z : Nat) (f : Nat → Nat → K) : K :=
  if 60 ≤ z % 512 ∧ z % 512 < 509 then f (z % 512 - 60) (z / 512) else 0

def view (q : Stack) (pub : Nat → K) (y : Nat) : K :=
  if y < trY then committed q y
  else if y < sigY then stream q (y-trY)
  else if y < pubY then signature q (y-sigY)
  else if y < xsY then pub (y-pubY)
  else if y < ysY then window (y-xsY) fun r l => msg q (2052+r) l
  else if y < mdY then window (y-ysY) fun r l => unpackStack32 q (yAddr (2052+r) l)
  else if y < oneY then unpackStack32 q (yAddr 2051 (y-mdY))
  else if y = oneY then 1 else 0

variable (q : Stack) (pub : Nat → K)

theorem stream_view {i : Nat} (hi : i < 34875) :
    (K.lane (view q pub (trY+i))).toBitVec = Emit.lane q i := by
  unfold view
  rw [ite_eq_right (by omega), ite_eq_left (by unfold sigY; omega), Nat.add_sub_cancel_left,
    stream, ite_eq_left hi]
  rfl

theorem signature_view :
    (Emit.packet q).σ = sigAt' (fun y => ⟨K.lane (view q pub y)⟩) sigY := by
  unfold Emit.packet
  apply sigOf_eq_sigAt4
  intro i hi
  unfold view
  rw [ite_eq_right (by unfold sigY; omega), ite_eq_right (by omega), ite_eq_left (by unfold pubY; omega),
    Nat.add_sub_cancel_left, signature, ite_eq_left hi]
  unfold Emit.lane stW sigBase streamBase
  rw [Nat.add_assoc]
  rfl

theorem trace_view :
    Q.decode6 Emit.plan ((List.range 34875).map (fun i => (K.lane (view q pub (trY+i))).toBitVec)) =
      (Emit.packet q).tr := by
  have eq := List.map_congr_left (l := List.range 34875) fun i hi =>
    stream_view q pub (List.mem_range.mp hi)
  rw [eq]
  have f := plan4OutFacts_of_ok Emit.geometry.2.2.2
  exact decode6_readTrace4 (Emit.lane q) f.hPlens (fun l hl => (f.hLens8 l hl).1) (le_of_eq f.hTot)

/-- The arithmetic verifier and the outer extractor read exactly the same
    proof, including both the ordered authentication trace and its signature. -/
def decoded (words : Nat → K) : Signed :=
  let tr := Q.decode6 Emit.plan ((List.range 34875).map (fun i => (K.lane (words (trY+i))).toBitVec))
  ⟨Link4.reassemble4 Emit.plan tr, tr, sigAt' (fun y => ⟨K.lane (words y)⟩) sigY⟩

theorem decoded_eq : decoded (view q pub) = Emit.packet q :=
  congrArg₂ (fun tr sig => (⟨Link4.reassemble4 Emit.plan tr, tr, sig⟩ : Signed))
    (trace_view q pub) (signature_view q pub).symm

attribute [local irreducible] decoded Emit.packet parse replay decision

open Lvm6.V Lvm6.Subfield32.Fast Lvm6.Subfield32.Snd Packed674.Machine in
theorem checked {a : Packet} {π : Proof} {vk c : Digest} {L : Log} {h : Header}
    (accepted : Packed674.Front.Accepted L vk c π) (valid : a.Valid L π)
    (link : Links h (hdrView P17B (hdrBytesB a.front)))
    (read : parse (decoded (view q pub)).π = some h)
    (signed : SigOk h.vk (traceDigest (decoded (view q pub)).tr) (decoded (view q pub)).σ = true)
    (run : (replay decision h).runSeq (decoded (view q pub)).tr = some true) :
    Emit.Checked vk c q h := by
  obtain ⟨key,stmt⟩ := bind_final accepted valid link
  rw [decoded_eq] at read signed run
  rw [key] at signed
  exact Emit.checked_of_replay key stmt read signed run

theorem public_view {i : Nat} (hi : i < 1024) : view q pub (pubY+i) = pub i := by
  unfold view
  rw [ite_eq_right (by unfold pubY sigY; omega), ite_eq_right (by unfold pubY; omega),
    ite_eq_right (by omega), ite_eq_left (by unfold xsY; omega), Nat.add_sub_cancel_left]

private theorem window_at {r : Nat} (hr : r < 449) (l : Nat) (f : Nat → Nat → K) :
    window (512*l + 60 + r) f = f r l := by
  unfold window
  rw [ite_eq_left (by omega), show (512*l+60+r) % 512 - 60 = r by omega,
    show (512*l+60+r) / 512 = l by omega]

theorem x_view {r l : Nat} (hr : r < 449) (hl : l < 17) :
    view q pub (xsY + (512*l+60+r)) = msg q (2052+r) l := by
  unfold view
  rw [ite_eq_right (by unfold xsY pubY sigY; omega),
    ite_eq_right (by unfold xsY pubY; omega),
    ite_eq_right (by unfold xsY; omega),
    ite_eq_right (by omega),
    ite_eq_left (by unfold ysY; omega)]
  rw [Nat.add_sub_cancel_left, window_at hr]

theorem y_view {r l : Nat} (hr : r < 449) (hl : l < 4) :
    view q pub (ysY + (512*l+60+r)) = unpackStack32 q (yAddr (2052+r) l) := by
  unfold view
  rw [ite_eq_right (by unfold ysY xsY pubY sigY; omega),
    ite_eq_right (by unfold ysY xsY pubY; omega),
    ite_eq_right (by unfold ysY xsY; omega),
    ite_eq_right (by unfold ysY; omega),
    ite_eq_right (by omega),
    ite_eq_left (by unfold mdY; omega)]
  rw [Nat.add_sub_cancel_left, window_at hr]

theorem digest_view {l : Nat} (hl : l < 4) :
    view q pub (mdY+l) = unpackStack32 q (yAddr 2051 l) := by
  unfold view
  rw [ite_eq_right (by unfold mdY ysY xsY pubY sigY; omega),
    ite_eq_right (by unfold mdY ysY xsY pubY; omega),
    ite_eq_right (by unfold mdY ysY xsY; omega),
    ite_eq_right (by unfold mdY ysY; omega),
    ite_eq_right (by unfold mdY; omega),
    ite_eq_right (by omega),
    ite_eq_left (by unfold oneY; omega)]
  rw [Nat.add_sub_cancel_left]

end Packed674.Unified.Terminal.Placement

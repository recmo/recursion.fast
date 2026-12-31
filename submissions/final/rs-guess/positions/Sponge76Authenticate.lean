import Sponge76Signature
import Child76Facts

namespace Trial.Entry.Capture.Sponge
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.KSponge Lvm.QLink
open Lvm.Typed Lvm.Bits Lvm.BitsTab Lvm6 Lvm6.Q Lvm6.Node Lvm6.Node.Dep Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Node Lvm6.Inner4Ary.Link4 Lvm6.V
open Packed674 Packed674.Unified Packed674.Unified.Terminal Packed674.Columns14.Internal
open Lvm6.Inner4Ary.Ty2 Lvm6.Tower32 Lvm.E2V
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192
noncomputable section
attribute [local irreducible] sigSpecsW gPre qsigW digWordK

variable (z : Idx → E2)

theorem digest_eq (stmt : Digest)
    (h : ∀ l < 4, unpackStack32 (Bridge.unpack z) (cell l 2487) = (digWordK stmt l).toBF64) :
    stmt = stDigest (rowState z 2487) := by
  let v := fun i => digWordK stmt i
  have a : digAt v 0 = stmt := by
    apply digAt_of_digWordK
    intro l _
    simp [v]
  rw [← a]
  apply Lvm6.QK.W.digAt_of_cells6 (Yt := extendedOut z) (i := 2487)
  intro l hl
  have e : extendedOut z 2487 l = unpackStack32 (Bridge.unpack z) (cell l 2487) := by
    rw [extendedOut,ite_eq_left (by decide : 2487 < 2560),outWord,stateWord,cell,
      Nat.mul_comm 2560]
    rfl
  simp [e,h l hl,v]

theorem child_outputs {v : Nat → FK} (w : SignatureWiring z v)
    (e : ∀ i < 8, v (12+i) = v (sigI4.ys+4*447+i)) :
    digAt v 12 = stDigest (rowState z 2485) ∧ digAt v 16 = stDigest (rowState z 2486) := by
  constructor
  · apply Lvm6.QK.W.digAt_of_cells6 (Yt := extendedOut z) (i := 2485)
    intro l hl
    rw [e _ (by omega)]
    exact w.y 447 (by decide) l hl
  · apply Lvm6.QK.W.digAt_of_cells6 (Yt := extendedOut z) (i := 2486)
    intro l hl
    rw [show 16+l = 12+(4+l) by omega,e _ (by omega),
      show sigI4.ys+4*447+(4+l) = sigI4.ys+4*448+l by omega]
    exact w.y 448 (by decide) l hl

theorem child_cells {c : Ctx} {M : Mem} {I : SigIn} {p : Ptr}
    (h : Ok c M (Trial.header Trial.Replay.cfg I) p) (flag : M.k I.flag = 1) :
    ∀ i < 8, M.k (12+i) = M.k (I.ys+4*447+i) := by
  unfold Trial.header at h
  obtain ⟨_,h,_⟩ := Lvm.QSig.ok_bind' h
  obtain ⟨_,h,_⟩ := Lvm.QSig.ok_bind' h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨_,h,_⟩ := Lvm.QSig.ok_bind' h
  obtain ⟨_,h,_⟩ := Lvm.QSig.ok_bind' h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨_,hy,_⟩ := ok_bind h
  intro i hi
  obtain ⟨_,e⟩ := ok_forN hy i hi
  simp only [hdrLaneC,← Nat.add_assoc] at e
  exact assertEqKK_spec e.1 e.2 flag

open Trial.Entry.DynamicMatrix.Child
open Trial.Entry.Child76 (Satisfied76 HeaderFacts76 head76 packet)

theorem authenticate {a b : Array Nat} {ly : Lay} {u : Nat → FK}
    (sat : Satisfied76 a b ly u)
    (flag : (memOf ly u).k (pbC+1) = 1)
    (s : valid z) (w : SignatureWiring z (memOf ly u).k)
    (enc : traceStream z = tagTrace :: traceBytes (packet (memOf ly u)).tr) :
    let M := memOf ly u
    HeaderFacts76 M sigI4 ∧
    stDigest (rowState z 2487) = nodeStmt (digAt M.k 12) (digAt M.k 16) ∧
    SigOk (head76 M).vk (traceDigest (packet M).tr) (packet M).σ = true := by
  obtain ⟨ks,md⟩ := signature_inputs z s w _ enc
  have facts := sat.header flag ks
  obtain ⟨_,_,⟨_,hs,_⟩,_⟩ := Child76.circuit sat.main
  obtain ⟨x,y⟩ := child_outputs z w (child_cells hs flag)
  exact ⟨facts,by rw [x,y,parent_node z s],Child76.signature facts md⟩

open Lvm6.QK Lvm6.QD

def StreamWiring (M : Mem) : Prop :=
  ∀ i < 34643, M.k (sbC+i) = FK.ofBF64 (unpackStack32 (Bridge.unpack z) (950272+i))

theorem byte_eq {M : Mem} (hw : StreamWiring z M) (p : Nat) (hp : p < 277144) :
    (traceWords z (p/8) >>> (8*(p%8)).toUInt64).toUInt8 = (wordsBytes (wsOf M)).getD p 0 := by
  have hb : p%8 < 8 := Nat.mod_lt _ (by decide)
  have hc := (laneK_wsOf M (j := p/8) (by omega)).trans (hw _ (by omega))
  have hl : lw (wsOf M) (p/8) =
      (unpackStack32 (Bridge.unpack z) (950272+p/8)).toBitVec.toNat := by
    rw [← laneK_val,hc]
    rfl
  conv_rhs => rw [← Nat.div_add_mod p 8]
  rw [byte_of_lane _ _ _ hb,toUInt8_mod,hl]
  exact Lvm6.QK.W.byteW_lane6 _ hb

theorem encoded {M : Mem} {a b : Array Nat} (h : Child76.Trace M a b) (hw : StreamWiring z M) :
    traceStream z = tagTrace :: traceBytes (packet M).tr := by
  refine Eq.trans ?_ h.auth.encoded
  have sz : 277144 ≤ (wordsBytes (wsOf M)).length := by
    rw [wordsBytes_length,wsOf_length]
    decide
  unfold traceStream
  refine List.ext_getElem (by rw [List.length_ofFn,List.length_take]; omega) fun p hp _ => ?_
  rw [List.length_ofFn] at hp
  rw [List.getElem_ofFn,List.getElem_take,byte_eq z hw _ hp,List.getD_eq_getElem _ _ (by omega)]

theorem authenticate_of_cells {a b : Array Nat} {ly : Lay} {u : Nat → FK}
    (sat : Satisfied76 a b ly u)
    (flag : (memOf ly u).k (pbC+1) = 1) (ha : a.size = 7) (hb : b.size = 4)
    (s : valid z) (w : SignatureWiring z (memOf ly u).k) (hw : StreamWiring z (memOf ly u)) :
    let M := memOf ly u
    HeaderFacts76 M sigI4 ∧
    stDigest (rowState z 2487) = nodeStmt (digAt M.k 12) (digAt M.k 16) ∧
    SigOk (head76 M).vk (traceDigest (packet M).tr) (packet M).σ = true :=
  authenticate z sat flag s w (encoded z (sat.trace flag ha hb) hw)

end
end Trial.Entry.Capture.Sponge

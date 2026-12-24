import PackedHistoryPlan
import PackedExtTerminal

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.V Lvm6.CompactB Lvm6.Balanced
open Lvm6.Subfield32.Fast
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000
open scoped Classical

structure Packet where
  front : Proof
  st : Digest
  u : Wire.Cursor
  last : NS
  initial : Digest × Array Packed674.Sample
  cl : FClaim
  dot : Dot7
  eq : Equation
  exec : BEEP.Execution

namespace Packet
variable (a : Packet)
def tape (π : Proof) := Chain.virtual π a.front
noncomputable def weight := BEEP.frontWeight (BEEP.frontWord a.cl) a.eq.lambda.toE2
noncomputable def start := a.exec.start a.cl.v a.initial a.eq

structure Valid (L : Log) (π : Proof) : Prop where
  clean : ¬FullBad L
  expanded : Front.expand π = some a.front
  layout : InputLayout π a.initial a.exec
  view : Chain.View π a.front (a.tape π)
  ver : (Chain.piece (a.tape π) (Chain.span 1)).data.getD 7 0 = 3
  anchor : Chain.At L (a.tape π) 2 a.st
  anchored : Wire.Anchored L a.st
  seed : Wire.Success L (Wire.seed .first) {pi := π,st := a.st,k := Front.packedSize} a.initial a.u
  pin : a.exec.first.block.seed.query = Wire.seedQuery {pi := π,st := a.st,k := Front.packedSize}
  samples : a.initial.2 = BEEP.seedSamples a.exec.first.block.seed.draw a.u.pending
  before : Chain.At L (a.tape π) 32 a.u.st
  pending : a.u.pending = π.extract 6264 6360
  drive : ∀ k : NS → OProg Bool, (k a.last).runLog L = some true →
    (driveN a.front [] Front.schedule (Front.startState a.u) k).runLog L = some true
  stop : a.last.off = a.front.size
  empty : a.last.buf.isEmpty = true
  frontClaim : BEEP.frontWitness (hdrView P17B (hdrBytesB a.front)) a.front a.last.acc.reverse =
    some ((a.cl,a.dot),[])
  atMix : Chain.At L (a.tape π) 213 a.last.st
  run : a.exec.Run L {a.u with st := a.last.st,pending := a.last.buf} a.cl.v a.initial a.eq
  hist : Chain.HistoryAt L (a.tape π) π a.exec
  projected : BEEP.projected a.exec.first.block a.weight
    (BEEP.baseView a.exec.middle.block a.exec.last a.exec.poly) = a.eq.required.toE2

variable {a} {L : Log} {π : Proof}
theorem Valid.frontData (h : a.Valid L π) {p : Nat} {s : Digest} {q : ByteArray} {t : Log}
    (tr : Chain.Trail L (a.tape π) t p s) (hist : History L q t) :
    Chain.FrontData t p a.cl :=
  ⟨L,_,π,a.front,s,a.u,a.last,a.dot,tr,h.view,⟨q,hist⟩,h.clean,h.before,h.pending,h.atMix,h.drive,h.frontClaim⟩

end Packet

theorem LiveTranscript.packet {book : Log → Ledger} {L : Log} {vk c : Digest} {π : Proof}
    (h : LiveTranscript book L vk c π) : ∃ a : Packet, a.Valid L π := by
  obtain ⟨front,d,st,u,initial,he,hf,hdr,first,second,anchor,seeded,rest⟩ := h.front.start
  obtain ⟨ha,hp,hk,_⟩ := Wire.seed_run seeded anchor
  obtain ⟨last,target,dot,sizes,eq,t,hl,hr,off,buf,claim,op,test⟩ := Front.after_seed rest
  obtain ⟨exec,run,pin,vals⟩ := BEEP.Execution.run ⟨⟨seeded,anchor⟩⟩ (hl ha) op
  obtain ⟨cl,read,rfl,_,_,_,projected⟩ := run.bound h.bits.2.2 claim test
  have layout := input_layout seeded anchor (hl ha) run
  have view := Chain.virtual_view (π := π) (le_trans (by decide) layout.high₂.len) hf
  obtain ⟨mix,hv,start⟩ := Chain.starting view h.unique first second seeded hr buf (hl ha) run
  have head := Chain.at_header (v := Chain.virtual π front) h.unique first (st := st) (by
    change (digestBytes d ++ (Chain.virtual π front).extract 0 840,st) ∈ L
    rwa [view.header]) Chain.schedule_fit.header
  have q : Wire.seedQuery {pi := π,st,k := Front.packedSize} =
      digestBytes st ++ Chain.piece (Chain.virtual π front) (840,40) := by
    simp only [Wire.seedQuery,Front.packedSize,ByteArray.empty_append,ByteArray.extract_append_extract,
      Nat.min_eq_left (by decide : 6224 ≤ 6224+32),Nat.max_eq_right (by decide : 6224+32 ≤ 6224+40)]
    exact congrArg (digestBytes st ++ ·) (view.seed 6224 6264 (by decide) (by decide) (by decide)).symm
  obtain ⟨seed,_,_,pending⟩ := Chain.seed_route seeded _ _ q
  exact ⟨⟨front,st,u,last,initial,cl,dot,eq,exec⟩,h.clean,he,layout,view,view.version hdr,head,anchor,seeded,
    pin,vals,seed _ Chain.schedule_fit.seed head,pending,hr,off,buf,read,mix,run,Chain.history view run hv start,
    projected⟩

end Packed674.Machine

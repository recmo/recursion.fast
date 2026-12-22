import PackedBEEPExecution

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB
set_option maxRecDepth 8000
set_option maxHeartbeats 450000

theorem LiveTranscript.execution {book : Log → Ledger} {L : Log} {vk c : Digest} {pi : Proof}
    (h : LiveTranscript book L vk c pi) :
    6416 ≤ pi.size ∧ ∃ (front : ByteArray) (u : Wire.Cursor) (last : NS), ∃ (initial : Digest × Array Sample), ∃ i target dot sizes eq t, ∃ exec : BEEP.Execution,
      Front.expand pi = some front ∧ Wire.Anchored L last.st ∧ FrozenRoot .first L initial.1 i ∧
      (∀ k : NS → OProg Bool, (k last).runLog L = some true →
        (driveN front [] Front.schedule (Front.startState u) k).runLog L = some true) ∧
      last.off = front.size ∧ last.buf.isEmpty = true ∧
      Front.frontClaim (hdrView P17B (Lvm6.Subfield32.Fast.hdrBytesB front)) front last.acc.reverse =
        some ((target,dot),[]) ∧
      Wire.Success L (Wire.opening target initial) {u with st := last.st,pending := last.buf}
        (sizes,eq) t ∧ exec.Run L {u with st := last.st,pending := last.buf} target initial eq ∧
      (∃ st, BEEP.Seeded L 0 initial {pi,st,k := Front.packedSize} u ∧
        exec.first.block.seed.query = Wire.seedQuery {pi,st,k := Front.packedSize} ∧
        initial.2 = BEEP.seedSamples exec.first.block.seed.draw u.pending) ∧
      (projectWith dot eq == eq.required) = true ∧
      ∃ d, let q := digestBytes last.st ++ ((last.buf ++ pi.extract 6360 6408) ++ pi.extract 6408 6416)
           Chain L q ∧ (q,d) ∈ L ∧ Wire.ticket d < Wire.fee 4 ∧ Wire.fieldOf d = eq.lambda.toE2 := by
  obtain ⟨front,_,st,u,initial,he,_,_,_,_,anchor,seeded,rest⟩ := h.front.start
  obtain ⟨i,frozen⟩ := frozen_seed seeded anchor h.clean (by change 0 + 72 ≤ queryCap; decide)
  obtain ⟨ha,hp,hk,_⟩ := Wire.seed_run seeded anchor
  obtain ⟨last,target,dot,sizes,eq,t,hl,hr,off,buf,claim,op,test⟩ := Front.after_seed rest
  obtain ⟨len,chain,d,hm,paid,field⟩ := Wire.opening_mix op (hl ha)
  change u.k = 6360 at hk
  change u.pi = pi at hp
  simp only [Wire.mixRequest,hk,hp] at len chain hm
  obtain ⟨exec,run,pin,vals⟩ := BEEP.Execution.run ⟨⟨seeded,anchor⟩⟩ (hl ha) op
  exact ⟨len,front,u,last,initial,i,target,dot,sizes,eq,t,exec,he,hl ha,frozen,hr,off,buf,claim,op,run,⟨st,⟨⟨seeded,anchor⟩⟩,pin,vals⟩,test,
    d,chain,hm,paid,field⟩

end Packed674.Machine

import UnifiedBridge
import UnifiedSchedule

namespace Packed674.Unified
open RecursionFast Lvm6 Lvm6.Inner4Ary
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- Fixed version, data height, stack and opening parameters.
    The version identifies the complete parameter set including the ladder. -/
def parameterBytes : ByteArray :=
  ⟨#[2,17,22,194,8,5,22,20,6,6,27,20,21,20,16,16,
      17,16,2,2,24,12,8,44,0,0,0,0,0,0,0,0]⟩

def nodeHeader (h : Header) : Hdr4 :=
  let p := (h.body.extract 96 816).data.toList
  ⟨2, 0, readDigestAt h.body 32, readDigestAt h.body 0, h.vk,
    ((List.range 44).map fun i => rdE p (16*i), rdE p (16*44))⟩

def treeHeader (h : Header) : Hdr4 :=
  ⟨0, 131072, readDigestAt h.body 64, Lvm.zeroDigest, h.vk, ([],0)⟩

def validHeader (h : Header) : Bool :=
  decide (h.body.size = 166408 - 104) &&
  h.body.extract 816 848 == parameterBytes &&
  decide (h.A = nodeStmt (nodeHeader h).c' (nodeHeader h).h) &&
  decide (h.B = leafStmt (treeHeader h).h (2^17))

def transcriptHeader (h : Header) : ByteArray :=
  "SUniWH02".toUTF8 ++ Lvm.digestBytes h.A ++ Lvm.digestBytes h.B ++ Lvm.digestBytes h.vk ++
    h.body.extract 0 848

/-- The arithmetic decision consumes the events of one walk. No requested
    statement reaches the transcript or the arithmetic decision. -/
def replay (check : Header → List NV4 → Bool) (h : Header) : OProg Bool :=
  if validHeader h then
    .query ⟨q0Inner4.toArray⟩ fun a =>
      .query (Lvm.digestBytes a ++ transcriptHeader h) fun st =>
        walk4 h.body shape.levels schedule ⟨848, ByteArray.empty, st, [], [], []⟩
          fun ns => .ret (decide (ns.off = h.body.size) && check h ns.acc)
  else .ret false

theorem replay_queries (check : Header → List NV4 → Bool) (h : Header) (H : ByteArray → Digest) :
    ((replay check h).queries H).length ≤ 1585 := by
  unfold replay
  cases validHeader h
  · simp [OProg.queries]
  · simp only [ite_true, OProg.queries, List.length_cons]
    have n : (schedule.map (Shape4.queriesI4 shape.levels)).sum = 1583 := by decide +kernel
    let st := H (Lvm.digestBytes (H ⟨q0Inner4.toArray⟩) ++ transcriptHeader h)
    let ns : NS4 := ⟨848, ByteArray.empty, st, [], [], []⟩
    let done : NS4 → OProg Bool := fun s => .ret (decide (s.off = h.body.size) && check h s.acc)
    have hq := queries_walk4_le H h.body shape.levels schedule ns done 0
      (fun _ => by simp [done, OProg.queries])
    dsimp only [ns, done, st] at hq
    omega

theorem verify_queries (check : Header → List NV4 → Bool) (vk c : Digest)
    (π : Proof) (H : ByteArray → Digest) :
    ((verify (replay check) vk c π).queries H).length ≤ 1585 := by
  unfold verify
  cases parse π with
  | none => simp [OProg.queries]
  | some h =>
    simp only [Joint.select]
    split_ifs <;> first | exact replay_queries _ _ _ | simp [OProg.queries]

end Packed674.Unified

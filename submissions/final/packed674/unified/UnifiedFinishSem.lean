import UnifiedFinish

namespace Packed674.Unified.Emit
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Out Packed674.Machine LeanVM.Parameters Lvm6.Balanced
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

def output (q : Stack) (h : Header) : Wit := .node h.A h.B (packet q) (packet q)

structure Checked (vk c : Digest) (q : Stack) (h : Header) : Prop where
  key : h.vk = vk
  statement : c = nodeStmt h.A h.B
  read : parse (packet q).π = some h
  size : (packet q).π.size < 2^64
  count : (packet q).tr.length ≤ qVlvm
  cap : ∀ e ∈ (packet q).tr, e.1.size ≤ queryCap
  signed : SigOk vk (traceDigest (packet q).tr) (packet q).σ = true
  replayed : (replay decision h).runSeq (packet q).tr = some true

attribute [local irreducible] packet unpack finishUnary emit normalization install semXIR decodeWit

theorem Checked.rel {vk c : Digest} {q : Stack} {h : Header} (ok : Checked vk c q h) :
    Rel (accV dispatch vk) c (output q h) := by
  let S := XB.submissionOfB dispatch (machineExtract terminal) (Machine.machine terminal)
  have eq : S.acc = accV dispatch := acc_eq dispatch _ rfl rfl
  rw [← eq,ok.statement,← ok.key]
  exact (single_replay S rfl h _ ok.read).mpr
    ⟨ok.size,ok.count,ok.cap,by rw [ok.key]; exact ok.signed,ok.replayed⟩

theorem packet_padded (q : Stack) : packet (padded q) = packet q := by
  unfold packet lane
  rw [padded_unpack]

theorem finish_sem (I : Array Word) (s : St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (empty : s.o = #[]) (q : Stack) (T : Tup E2 4)
    (hd : DegLE (Recovery.degree 0) T) (atMem : DecodedAt 0 T s.M)
    (children : Packed674.Machine.Children T q)
    {vk c : Digest} {h : Header} (ok : Checked vk c q h) :
    decodeWit (semXIR I finishUnary s).o.toList = some (output q h) := by
  let a := semXIR I (normalization 0) s
  let b := semXIR I install a
  let z := semXIR I unpack b
  obtain ⟨ha,data,_⟩ := normalization_sem 0 T I s hs hz hd atMem
  have size : XB.mem6B ≤ a.M.size := by unfold a; rw [size_sem]; exact hz
  have childData : ChildData q a.M := by
    intro i hi j hj
    exact (data _ (by omega : 20+i < 32) _ (by
      change 4*j+3 < 32768
      omega)).trans (children i hi j hj)
  obtain ⟨hb,heap⟩ := install_sem q I a ha size childData
  have room : XB.mem6B ≤ b.M.size := by unfold b; rw [size_sem]; exact size
  have no : b.o = #[] := by
    unfold b a
    rw [sem_o _ _ _ (install_static 0).2.2.1,sem_o _ _ _ (normalization_static 0 0).2.2.1,empty]
  obtain ⟨hz',out,got⟩ := unpack_sem I b hb room _ heap
  rw [packet_padded] at got
  have read : parse (child z.M tB6 (tB6+34875)).π = some h := by rw [got]; exact ok.read
  have eq := node_sem I z hz' tB6 (tB6+34875) (by decide)
    (by change tB6 + 34875 < 2^40; decide) (by decide) (by decide)
  rw [binding _ _ _ h read,got,out,no,Array.toList_empty,List.nil_append] at eq
  rw [finishUnary,semXIR_seq,semXIR_seq,semXIR_seq,emit]
  change decodeWit (semXIR I (nodeOut tB6 (tB6+34875)) z).o.toList = _
  rw [eq]
  exact decodeWit_witWords _ (fits_of_rel ok.rel)

end Packed674.Unified.Emit

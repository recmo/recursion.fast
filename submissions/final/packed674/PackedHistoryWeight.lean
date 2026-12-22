import PackedHistoryMix
import PackedBEEPChallenge
import PackedBEEPRouting

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Adaptive.DensePruning PackedTable Table BEEP LeanVM.Parameters Chain
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

def firstWeightAt (t : Log) : Weight × E2 :=
  if h : ∃ cl, FrontData t t.length cl then
    let r := Wire.fieldOf (Chain.digestAt t 213)
    (frontWeight (frontWord h.choose) r, firstBatch h.choose.v.toE2 ((queryAt t 213).extract 32 80) r)
  else (0,0)

def messageAt {k : Fin 3} (x : Position k → Word) (pre t : Log) :=
  BEEP.select x (dataAt pre t k) (samplesAt t (seedIndex k)).toList

def layerBase {u : Assignment keys} (i : Fin (maskLimit u)) (k : Fin 3)
    (input : Log → Weight × E2) : Base (coordinates u k) := fun pre _ t =>
  let x := coordinates u k
  let R := if hr : ¬ Repeats 16 x then chartAt u k i hr else ∅
  initialLayer k x (dataAt pre t k) (input t).1 (input t).2 (samplesAt t (seedIndex k)).toList R

namespace Packet
variable {a : Packet} {L t : Log} {π : Proof} {n : Nat} {s : Digest} {q : ByteArray}

theorem Valid.seeded (h : a.Valid L π) :
    Seeded L 0 a.initial {pi := π,st := a.st,k := Front.packedSize} a.u :=
  ⟨⟨h.seed,h.anchored⟩⟩

theorem Valid.mix_at (h : a.Valid L π) (tr : Trail L (a.tape π) t n s) (hi : 214 ≤ n)
    (hist : History L q t) :
    queryAt t 213 = (groupSeg a.exec.u a.exec.v).query ∧
    Wire.fieldOf (Chain.digestAt t 213) = a.eq.lambda.toE2 := by
  obtain ⟨z,d,get,ans⟩ := tr.data 213 hi
  have eq : d = a.exec.v.st := Option.some.inj (ans.symm.trans h.hist.first.state.answer)
  have mem := hist.sub _ (List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨213,get⟩))
  obtain ⟨_,read,_,field,_⟩ := Wire.group_ok h.run.mix
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => h.clean (.inr (.inl bad))
  rw [queryAt,Chain.digestAt,get,Option.getD_some]
  exact ⟨congrArg Prod.fst (List.inj_on_of_nodup_map nd mem read eq),
    (congrArg Wire.fieldOf eq).trans field⟩

theorem Valid.weight_at (h : a.Valid L π) (tr : Trail L (a.tape π) t n s) (hi : 214 ≤ n)
    (hist : History L q t) : firstWeightAt t = (a.weight,a.start.2.1.toE2) := by
  have fd : FrontData t t.length a.cl := by rw [tr.len]; exact h.frontData tr hist
  have ex : ∃ cl, FrontData t t.length cl := ⟨a.cl,fd⟩
  obtain ⟨query,field⟩ := h.mix_at tr hi hist
  rw [firstWeightAt,dite_eq_left ex,ex.choose_spec.unique fd (by rw [tr.len]; omega),query,field,
    h.mix_query.2]
  exact Prod.ext rfl (initialBatch a.cl.v a.exec.answers a.eq.lambda).symm

end Packet
end
end Packed674.Machine

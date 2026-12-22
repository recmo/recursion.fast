import PackedFuture

namespace Packed674.Machine.Future
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Finset
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 5000

def run (x : Future) (L : Log) : Future :=
  L.foldl (fun r e => advance e.1 e.2 r) x

theorem run_append (x : Future) (L tail : Log) : run x (L ++ tail) = run (run x L) tail :=
  List.foldl_append

theorem run_done (b : Bool) (L : Log) : run (.done b) L = .done b := by
  induction L with
  | nil => rfl
  | cons e L ih => exact ih

theorem run_wait (q : ByteArray) (next : Digest → Future) (L : Log)
    (fresh : q ∉ L.map Prod.fst) : run (.ask q next) L = .ask q next := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at fresh
    change run (advance e.1 e.2 (.ask q next)) L = _
    rw [advance,ite_eq_right (Ne.symm fresh.1)]
    exact ih fresh.2

theorem run_answer (q : ByteArray) (next : Digest → Future) (L tail : Log) (a : Digest)
    (unique : ((L ++ (q,a)::tail).map Prod.fst).Nodup) :
    run (.ask q next) (L ++ (q,a)::tail) = run (next a) tail := by
  have fresh : q ∉ L.map Prod.fst := by
    rw [List.map_append,List.map_cons,List.nodup_append] at unique
    exact fun h => unique.2.2 q h q (List.mem_cons_self ..) rfl
  rw [run_append,run_wait q next L fresh]
  change run (advance q a (.ask q next)) tail = _
  rw [advance,ite_eq_left rfl]

theorem tracked {p : Plan} {x : Future} {L : Log} (ne : L ≠ []) (mem : x ∈ track p L)
    (tail : Log) : run x tail ∈ track p (L ++ tail) := by
  induction tail using List.reverseRecOn with
  | nil => simpa [run] using mem
  | append_singleton tail e ih =>
    obtain ⟨q,a⟩ := e
    rw [← List.append_assoc,track_add,ite_eq_right (by simp [ne]),run_append]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

theorem safe {p : Plan} {L tail : Log} {q : ByteArray} {a : Digest} (ne : L ≠ [])
    (live : (book p ((L ++ [(q,a)]) ++ tail)).failed = false) :
    (run (p.issue L q a) tail).hit = false := by
  have mem : p.issue L q a ∈ track p (L ++ [(q,a)]) := by
    rw [track_add,ite_eq_right ne]
    exact .head _
  have final := tracked (by simp) mem tail
  by_contra! h
  have bad := List.any_eq_true.mpr ⟨_,final,Bool.eq_true_of_not_eq_false h⟩
  change (track p _).any hit = false at live
  rw [live] at bad
  contradiction

def field (price : Nat) (bad : Finset E2) (a : Digest) : Future :=
  .done (decide (a ∈ Wire.charged price bad))

def pair (price : Nat) (bad : Finset (E2 × E2)) (a : Digest) : Future :=
  .ask (digestBytes a ++ ByteArray.empty) fun b => .done (decide ((a,b) ∈ Wire.pairCharge price bad))

theorem field_cost {L q} (chain : Chain L q) (price : Nat) (bad : Finset E2)
    (bound : bad.card ≤ price) :
    Issued L q (fun a => (field price bad a).risk) := by
  simpa [field,risk] using Issued.field chain price bad bound

theorem pair_cost {L q} (chain : Chain L q) (price : Nat) (bad : Finset (E2 × E2))
    (bound : bad.card ≤ price*2^128) :
    Issued L q (fun a => (pair price bad a).risk) := by
  have generic (S : Finset (Digest × Digest)) (a : Digest) :
      (Future.ask (digestBytes a ++ ByteArray.empty) (fun b => .done (decide ((a,b) ∈ S)))).risk =
        Wire.credit S a := by
    simp only [risk,Wire.credit,decide_eq_true_eq]
  have he : (fun a => (pair price bad a).risk) = Wire.credit (Wire.pairCharge price bad) :=
    funext fun a => generic _ a
  rw [he]
  exact Issued.pair chain price bad bound
end
end Packed674.Machine.Future

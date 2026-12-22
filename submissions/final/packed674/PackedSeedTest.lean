import PackedSeedView

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.Balanced
open Layer Adaptive.DensePruning Finset LeanVM.Parameters Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 800000

theorem History.capped {L t : Log} {q : ByteArray} (h : History L q t) : q.size ≤ queryCap := by
  cases h <;> assumption

variable {k : Fin 3} (x : Position k → Word) (hm : ¬ MarkedFamily x) (hr : ¬ Repeats 16 x)
    (R : Finset (Position k))

def seedWord (pre : Log) (root : Digest) :=
  lanesWord (Charts.rows x (fun j => ((tree k).prefixRow (frozenPrefix pre root)
    root j.val).getD .empty) R)

def seedTest (hm : ¬ MarkedFamily x) (hr : ¬ Repeats 16 x) (R : Finset (Position k)) :
    Dispatch := fun pre q _ =>
  let word := seedWord x R pre (win q (q.size-40))
  Test.fields (Wire.seedPrice (tree k)) (BEEP.seedWindow x word (BEEP.floor k 0))
    (BEEP.seed_card x hm hr word _ (by unfold BEEP.floor; omega))

variable {L : Log} {j : Fin L.length} {c : Wire.Cursor} {s : BEEP.Segment 30}
    {d : Digest} {pi : Proof} {r : Reader d pi L}

attribute [local irreducible] seedWord BEEP.seedWindow Charts.rows rawRow Wire.seedRoot Wire.seedQuery tree
include hm hr in
theorem seed_assigned (clean : ¬FullBad L) (size : c.k+40 ≤ c.pi.size)
    (sep : s.query.size ≠ 69 ∧ s.query.size ≠ 261) (query : s.query = Wire.seedQuery c) {t : Log} (hist : History L s.query t)
    (root : RootEntry (tree k) L (Wire.seedRoot c) j) (cut : r.cutoff = j.val+1)
    (f : Dispatch)
    (select : ∀ pre tail, L = (pre ++ [(s.query,s.draw 0)]) ++ tail →
      (∃ a b, ((tree k).pair 1 a b,Wire.seedRoot c) ∈ pre) →
      f pre s.query t = seedTest x hm hr R pre s.query t) :
    s.Assigned L (schedule (demands f)) (Wire.seedPrice (tree k))
      (BEEP.seedWindow x (lanesWord (Charts.rows x (rawRow k r (Wire.seedRoot c)) R))
        (BEEP.floor k 0)) := by
  refine History.fields (n := 29) (s := s) hist clean f (Wire.seedPrice (tree k)) _ sep (BEEP.seed_card x hm hr (lanesWord (Charts.rows x (rawRow k r (Wire.seedRoot c)) R)) (BEEP.floor k 0) (by unfold BEEP.floor; omega)) ?_
  intro pre tail eq
  have cap : s.query.size ≤ queryCap := hist.capped
  have here : pre.length < L.length := by rw [eq]; simp
  have get : L[pre.length].1 = Wire.seedQuery c := by
    have e : L[pre.length]? = some (s.query,s.draw 0) := by rw [eq]; simp
    rw [List.getElem?_eq_getElem here,Option.some.injEq] at e
    rw [e,query]
  obtain ⟨a,b,e⟩ := root.query
  have mem := Wire.seed_before c size (query ▸ cap) clean ⟨pre.length,here⟩ get
    (List.mem_iff_getElem.mpr ⟨j.val,j.isLt,e⟩)
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp mem
  rw [List.length_take] at hi
  change i < min pre.length L.length at hi
  rw [List.getElem_take] at he
  have same := congrArg Fin.val (root.unique ⟨i,by omega⟩ (congrArg Prod.snd he))
  change i = j.val at same
  have early : j.val < pre.length := by omega
  have word : seedWord x R pre (win s.query (s.query.size-40)) =
      lanesWord (Charts.rows x (rawRow k r (Wire.seedRoot c)) R) := by
    rw [query,Wire.seed_suffix c size]
    unfold seedWord rawRow
    rw [cut,frozen_prefix root eq early]
  have sub : L.take pre.length = pre := by rw [eq,List.append_assoc,List.take_left]
  have hearly : ((tree k).pair 1 a b,Wire.seedRoot c) ∈ pre := by
    rw [← sub]
    exact List.mem_iff_getElem.mpr ⟨j.val,by rw [List.length_take]; omega,by rw [List.getElem_take,e]⟩
  rw [select _ _ eq ⟨a,b,hearly⟩]
  simp only [seedTest,word]

end
end Packed674.Machine

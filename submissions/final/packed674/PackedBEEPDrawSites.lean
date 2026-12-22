import PackedBEEPFrozen
import PackedBEEPChallenge

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset
open PackedTable Table
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section

abbrev Extras := Fin 3 → Log → Digest → Finset Nat
abbrev DrawPoly := Log → Log → E2[X]

def drawPast (k : Fin 3) (t : Log) : Log := if k = 2 then t.tail else t
def drawSpan (k : Fin 3) : Nat := if k = 2 then 336 else drawIndex k

def drawTest (k : Fin 3) (x : Position k → Word) (extra : Extras) (poly : DrawPoly) : Dispatch :=
  fun pre _ t =>
    let past := drawPast k t
    let root := rootAt past k
    let pre₀ := frozenPrefix pre root
    let cs := challengesAt past (blockIndex k)
    Test.positions (tree k) ((sites k pre₀ root x cs (poly pre t)).image Fin.val ∪ extra k pre root)

structure DrawHistory (L : Log) (v : Proof) (k : Fin 3) (req : Request) (t : Log) : Prop where
  hist : History L req.query t
  len : t.length = drawIndex k
  past : ∃ s, Trail L v (drawPast k t) (drawSpan k) s
  prev : ∀ pre, History pre req.query t → ∃ q, History pre q (drawPast k t)

variable {L t : Log} {v π : Proof} {k : Fin 3} {req : Request} {u : Assignment keys}
    {initial : Digest × Array Packed674.Sample} {c w : Wire.Cursor} {j : Fin L.length}

-- Collision exceptions are known when the draw starts. The row data
-- must remain fixed at the earlier root commitment.
def drawPrefix (L : Log) (req : Request) : Log :=
  L.takeWhile (fun e => decide (e.1 ≠ req.query))

theorem drawPrefix_eq {pre tail : Log} {a : Digest} (clean : ¬FullBad L)
    (eq : L = (pre ++ [(req.query,a)]) ++ tail) : drawPrefix L req = pre := by
  have nd : (L.map Prod.fst).Nodup := of_not_not fun h => clean (.inl h)
  rw [eq,List.append_assoc,List.map_append,List.nodup_append] at nd
  have absent : req.query ∉ pre.map Prod.fst := fun mem => nd.2.2 _ mem req.query (by simp) rfl
  have aux (xs : Log) (miss : req.query ∉ xs.map Prod.fst) :
      drawPrefix (xs ++ (req.query,a)::tail) req = xs := by
    induction xs with
    | nil => simp [drawPrefix]
    | cons hd tl ih =>
      have ne : hd.1 ≠ req.query := by intro e; exact miss (by simp [e])
      have rest := ih (fun m => miss (by simp [m]))
      simpa [drawPrefix,ne] using congrArg (List.cons hd) rest
  rw [eq,List.append_assoc]
  exact aux pre absent

def PositionsAssigned (k : Fin 3) (L : Log) (req : Request) (plan : Plan)
    (pre₀ : Log) (root : Digest) (x : Position k → Word) (cs : Array (FE2 × FE2))
    (P : E2[X]) (extra : Extras) :=
  ∀ pre a tail, L = (pre ++ [(req.query,a)]) ++ tail →
    pre ≠ [] ∧ plan.issue pre req.query =
      Future.test (tree k) ((sites k pre₀ root x cs P).image Fin.val ∪ extra k (drawPrefix L req) root)

theorem draw_late (k : Fin 3) : seedIndex k + 30 ≤ drawSpan k ∧ blockIndex k + 17 ≤ drawSpan k := by
  fin_cases k <;> decide

attribute [local irreducible] sites rootAt challengesAt frozenPrefix Routing.issue
theorem DrawHistory.assigned (h : DrawHistory L v k req t) (clean : ¬FullBad L)
    (r : Routing u) (i : Fin (maskLimit u)) (extra : Extras) (poly : DrawPoly)
    (post : r.draw k = drawTest k (coordinates u k) extra poly)
    (seed : Seeded L k initial c w) (a : At L v (seedIndex k+30) w.st)
    (entry : RootEntry (tree k) L initial.1 j)
    {cs : Array (FE2 × FE2)} (cap : Captured L v (blockIndex k) cs) (P : E2[X])
    (fixed : ∀ pre tail, L = pre ++ tail → History pre req.query t → poly pre t = P) :
    PositionsAssigned k L req (Machine.schedule (demands (r.issue i))) (L.take (j.val+1))
      initial.1 (coordinates u k) cs P extra := by
  intro pre d tail eq
  rw [drawPrefix_eq clean eq]
  obtain ⟨ne,issue⟩ := h.hist.issued clean (r.issue i) eq (by
    rw [Request.query,ByteArray.size_append,
      show (digestBytes req.state).size = 32 from req.state.size_toArray,Request.nonce,ByteArray.size_extract]
    omega)
  obtain ⟨s,tr⟩ := h.past
  have hist := h.hist.prefix clean eq
  obtain ⟨q,hq⟩ := h.prev pre hist
  rw [List.append_assoc] at eq
  have hp := fixed _ _ eq hist
  have hr := tr.rootAt clean (draw_late k).1 seed a eq hq
  have hf := tr.frozen clean (draw_late k).1 seed a eq hq entry
  have hc := tr.challengesAt (draw_late k).2 cap
  rw [hr] at hf
  refine ⟨ne,issue.trans ?_⟩
  rw [r.hit i (.draw k) _ _ _ h.len]
  change (r.draw k pre req.query t).run = _
  rw [post]
  simp only [drawTest,hp,hf,hr,hc,Test.positions]

end
end Packed674.Machine.Chain

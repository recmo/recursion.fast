import ColumnStart

/-! ## Roots -/

section
namespace Packed674.Columns14.Transcript
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece View queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Lvm.Replay Lvm6.V Lvm6.Subfield32.Snd Lvm6.Subfield32.Fast
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front Adaptive PackedTable Table BEEP.Grid
open Packed674.Wire
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
variable {L t : Log} {π front v : Proof} {u : Assignment keys}
    {c w : Cursor} {initial : Digest × Array Packed674.Sample} {j : Fin L.length}
    {last : NS} {r : Compact.Result} {e : Execution} {eq : Equation}
theorem preimage14 {l : Layer} {root : Digest} {cs : Array (FE2 × FE2)}
    {poly : Array FE2} {out : Array Packed674.Sample} {req : Request}
    (h : Reader.AuthAt L l root cs poly req out w) (width : LeafReader) :
    ∃ a b, (l.pair 1 a b,root) ∈ L := by
  obtain ⟨ps,z,_,len,ev⟩ := h.draw
  have evidence : Packed674.Wire.Evidence l root L cs poly ps z #[] out := by
    unfold Reader.EvidenceAt at ev
    split at ev
    next eq => rw [eq]; exact width ev _
    next => exact ev
  cases evidence with
  | done => cases l <;> cases len
  | @step p _ _ _ _ _ _ _ _ _ op =>
    obtain ⟨hp,_,_,_,link⟩ := op
    have low := (l.leaf_range p hp).1
    have big : 1 < l.count := by cases l <;> decide
    exact link.preimage.resolve_left (by rintro ⟨e,_⟩; omega)

theorem root14 {l : Layer} {root : Digest} {cs : Array (FE2 × FE2)}
    {poly : Array FE2} {out : Array Packed674.Sample} {req : Request} {i : Fin L.length}
    (h : Reader.AuthAt L l root cs poly req out w) (width : LeafReader)
    (seed : FrozenRoot l L root i) (clean : ¬FullBad L) :
    ∃ j, RootEntry l L root j ∧ j.val < i.val := by
  obtain ⟨a,b,mem⟩ := preimage14 h width
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp (seed.early _ mem)
  rw [List.length_take] at hj
  rw [List.getElem_take] at he
  have nd : (L.map Prod.snd).Nodup := Classical.byContradiction fun e => clean (.inr (.inl e))
  refine ⟨⟨j,by omega⟩,⟨⟨a,b,he⟩,by dsimp; omega,?_⟩,by dsimp; omega⟩
  intro k hk
  have eq : (L.map Prod.snd)[k.val]'(by simp) = (L.map Prod.snd)[j]'(by simp; omega) := by
    simpa only [List.getElem_map,he] using hk
  exact Fin.ext (nd.getElem_inj_iff.mp eq)

theorem frozen_next {k l : Fin 3} {st z : Reader.PartialOpening} {i d : Cursor} {f : Early}
    (run : Reader.EarlyAt L k l st z i d c w f) (clean : ¬FullBad L) :
    ∃ idx, FrozenRoot (tree l) L z.next.1 idx := by
  obtain ⟨b,t,fold,read,seed⟩ := run.link
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,empty,_⟩ := fold.layout
  obtain ⟨_,_,size,rfl⟩ := take_ok read
  exact frozen_seed seed.source.1 seed.source.2 clean (by rw [ByteArray.size_append,empty,size]; decide)

structure Roots (L : Log) (initial : Digest × Array Packed674.Sample) (e : Execution) where
  j₀ : Fin L.length
  j₁ : Fin L.length
  j₂ : Fin L.length
  first : RootEntry (tree 0) L initial.1 j₀
  middle : RootEntry (tree 1) L e.a.1.1 j₁
  last : RootEntry (tree 2) L e.b.1.1 j₂

theorem Start.roots (h : Start L v π front c w initial last r eq e) (width : LeafReader) :
    Nonempty (Roots L initial e) := by
  obtain ⟨a,b,m,n,ea,eb,first,middle,final⟩ := h.run.stages
  obtain ⟨_,s₀⟩ := frozen_seed h.seed.source.1 h.seed.source.2 h.clean h.room
  obtain ⟨_,s₁⟩ := frozen_next first h.clean
  obtain ⟨_,s₂⟩ := frozen_next middle h.clean
  obtain ⟨_,auth⟩ := final.auth
  obtain ⟨j₀,e₀,_⟩ := root14 first.auth width s₀ h.clean
  obtain ⟨j₁,e₁,_⟩ := root14 middle.auth width s₁ h.clean
  obtain ⟨j₂,e₂,_⟩ := root14 auth width s₂ h.clean
  exact ⟨⟨j₀,j₁,j₂,e₀,by rw [ea]; exact e₁,by rw [eb]; exact e₂⟩⟩
end
end Packed674.Columns14.Transcript

end

/-! ## FrontFinish -/

section
namespace Packed674.Columns14.Transcript
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece View queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Lvm.Replay Lvm6.V Lvm6.Subfield32.Snd Lvm6.Subfield32.Fast
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front Adaptive PackedTable Table BEEP.Grid
open Packed674.Wire
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
variable {L t : Log} {π front v : Proof} {u : Assignment keys}
    {c w : Cursor} {initial : Digest × Array Packed674.Sample} {j : Fin L.length}
    {last : NS} {r : Compact.Result} {e : Execution} {eq : Equation}
open Finset
def frontClaim (r : Compact.Result) (front : Proof) := r.claim (hdrView P17B (hdrBytesB front))
def startWeight (r : Compact.Result) (front : Proof) (eq : Equation) :=
  initialWeight (frontClaim r front) eq.lambda.toE2
def startState (r : Compact.Result) (front : Proof) (eq : Equation) (e : Execution)
    (initial : Digest × Array Packed674.Sample) :=
  Reader.start initial (r.outputs (hdrView P17B (hdrBytesB front))).1 e.answers eq.lambda

theorem Start.first_query (h : Start L v π front c w initial last r eq e) :
    let q := (groupSeg e.u e.v).query
    q.size = 88 ∧ e.u.st = last.st ∧ q.extract 32 80 = e.answers := by
  obtain ⟨_,_,sz,hu⟩ := take_ok h.run.answers
  have clear : last.buf = .empty := by simpa [ByteArray.isEmpty] using h.empty
  have pending : e.u.pending = e.answers := by rw [hu]; simp [clear]
  have size : (digestBytes e.u.st).size = 32 := e.u.st.size_toArray
  have bound := (group_ok h.run.mix).1
  refine ⟨?_,by rw [hu],?_⟩
  · simp only [groupSeg,ByteArray.size_append,pending,sz,size,ByteArray.size_extract]
    omega
  · rw [groupSeg,ByteArray.extract_append_right_exact _ _ _ _ size.le,size,pending]
    change (e.answers ++ _).extract 0 48 = _
    rw [ByteArray.extract_append_left_exact _ _ _ _ sz.ge,← sz,ByteArray.extract_zero_size]

attribute [local irreducible] Table.complete coordinates Seed.select recover extend extract
  firstLoss firstBatch initialWeight
theorem firstMix_eq {cl : FClaim} {q v : ByteArray} {pre : Log} {T : Tup E2 4}
    (data : FrontData t 203 cl) (msg : messageAt 0 (coordinates u 0) pre t = T)
    (payload : q.extract 32 80 = v) :
    (route.mix u (primary u) 0 pre q t).val = Test.fields 4 (firstLoss T cl v) (firstPrice _ _ _) := by
  subst T v
  have ex : ∃ a, FrontData t 203 a := ⟨cl,data⟩
  have eq := ex.choose_spec.unique data le_rfl
  change (firstMix u pre q t).val = _
  rw [firstMix,dite_eq_left ex]
  subst cl
  rfl

theorem Start.first_clear (h : Start L v π front c w initial last r eq e)
    (entry : RootEntry (tree 0) L initial.1 j) (sel : Selected route.events L u) :
    let T := Seed.select (coordinates (Table.complete L u) 0) (rowsBefore L 0 (j.val+1) initial.1) initial.2.toList
    (fun _ => eq.lambda.toE2) ∉ firstLoss T (frontClaim r front) e.answers := by
  intro T
  obtain ⟨size,st,payload⟩ := h.first_query
  have start : At L v 203 e.u.st := st.symm ▸ h.stop
  obtain ⟨t,hist,tr⟩ := start.trail_for (by decide) h.ver
    (e.u.pending ++ e.u.pi.extract e.u.k (e.u.k+8)) (by
      change (groupSeg e.u e.v).query.size ≤ queryCap
      rw [size]; decide)
  change History L (groupSeg e.u e.v).query t at hist
  have fd : FrontData t 203 (frontClaim r front) :=
    ⟨L,v,π,front,e.u.st,w,last,r,tr,h.view,⟨_,hist⟩,h.clean,h.before,h.buf,h.stop,h.drive,h.cap,rfl⟩
  refine assigned_group (l := 0) h.run.mix h.clean (sel.1 (primary _)) hist tr.len
    (by rw [size]; decide) _ (firstPrice _ _ _) ?_
  intro pre tail he hp
  have samples := tr.seed_samples h.clean h.view (by decide) h.seed h.before h.buf
  have msg := tr.messageAt h.clean (by decide) h.seed h.before he hp entry rfl
    (coordinates (Table.complete L u) 0) samples
  exact firstMix_eq fd msg payload

theorem Start.finish (h : Start L v π front c w initial last r eq e)
    (entry : RootEntry (tree 0) L initial.1 j) (sel : Selected route.events L u)
    {T : (Fin 4 → Bool) → Polynomial E2}
    (chosen : Seed.select (coordinates (Table.complete L u) 0) (rowsBefore L 0 (j.val+1) initial.1)
      initial.2.toList = T)
    (value : startWeight r front eq T = (startState r front eq e initial).target.toE2) :
    Packed674.Unified.Terminal.Grid.Compact.good Compact.columns Packed674.Unified.Terminal.liveLay
      (hdrView P17B (hdrBytesB front)) (recover (extend (extract T))) := by
  refine h.good entry sel (by rw [chosen]) ?_
  have clear := h.first_clear entry sel
  dsimp only at clear
  rw [chosen,firstLoss] at clear
  split at clear
  next ok => exact ok
  next bad =>
    apply False.elim
    apply clear
    refine mem_image.mpr ⟨eq.lambda.toE2,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    unfold startState Reader.start at value
    rw [Compact.Result.outputs_eq] at value
    exact (value.trans (initialBatch _ _ _)).symm
end
end Packed674.Columns14.Transcript

end

/-! ## Hidden -/

section
namespace Packed674.Columns14.Transcript
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece View queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Lvm.Replay Lvm6.V Lvm6.Subfield32.Snd Lvm6.Subfield32.Fast
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front Adaptive PackedTable Table BEEP.Grid
open Packed674.Wire
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
variable {L t : Log} {π front v : Proof} {u : Assignment keys}
    {c w : Cursor} {initial : Digest × Array Packed674.Sample} {j : Fin L.length}
    {last : NS} {r : Compact.Result} {e : Execution} {eq : Equation}
variable {pi : Proof}
open Basis

def pick (k : Fin 3) (L : Log) (j : Fin L.length) (seed : Digest × Array Packed674.Sample)
    (u : Assignment keys) :=
  Seed.select (coordinates (Table.complete L u) k) (rowsBefore L k (j.val+1) seed.1) seed.2.toList

def Roots.visible (h : Roots L initial e) (bytes : Reader.Bytes pi initial e) :
    ∀ k, Input.Visibility L pi k := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)))
  · refine ⟨L.take (h.j₀.val+1),initial.1,e.first.block,e.first.tail,
      fun u => interleaved 1 (pick 1 L h.j₁ e.a.1 u),bytes.high₀,rfl,?_⟩
    intro u v eq
    unfold pick
    rw [eq 1 (by decide)]
  · refine ⟨L.take (h.j₁.val+1),e.a.1.1,e.middle.block,e.middle.tail,
      fun u => interleaved 2 (pick 2 L h.j₂ e.b.1 u),bytes.high₁,rfl,?_⟩
    intro u v eq
    unfold pick
    rw [eq 2 (by decide)]
  · exact ⟨L.take (h.j₂.val+1),e.b.1.1,e.last,e.poly,fun _ => 0,bytes.high₂,rfl,fun _ _ _ => rfl⟩

theorem Roots.unhide (h : Roots L initial e) (bytes : Reader.Bytes pi initial e)
    (vis : Input.AllVisible (h.visible bytes) u) :
    Packet.HiddenOK 0 (L.take (h.j₀.val+1)) L initial.1 (Table.complete L u) e.first.block
      (full (Input.shift 0) (interleaved 1 (pick 1 L h.j₁ e.a.1 u)) e.first.tail) ∧
    Packet.HiddenOK 1 (L.take (h.j₁.val+1)) L e.a.1.1 (Table.complete L u) e.middle.block
      (full (Input.shift 1) (interleaved 2 (pick 2 L h.j₂ e.b.1 u)) e.middle.tail) ∧
    Packet.HiddenOK 2 (L.take (h.j₂.val+1)) L e.b.1.1 (Table.complete L u) e.last
      (terminalPoly (terminalPad e.poly 101)) := by
  constructor
  · rw [← Input.polynomial_early 0 (by decide) (interleaved 1 (pick 1 L h.j₁ e.a.1 u)) e.first.tail]
    exact vis 0
  constructor
  · rw [← Input.polynomial_early 1 (by decide) (interleaved 2 (pick 2 L h.j₂ e.b.1 u)) e.middle.tail]
    exact vis 1
  · rw [← Input.polynomial_last 0 e.poly]
    exact vis 2
end
end Packed674.Columns14.Transcript

end

/-! ## WeightRead -/

section
namespace Packed674.Columns14.Transcript
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece View queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Lvm.Replay Lvm6.V Lvm6.Subfield32.Snd Lvm6.Subfield32.Fast
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front Adaptive PackedTable Table BEEP.Grid
open Packed674.Wire
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
variable {L t : Log} {π front v : Proof} {u : Assignment keys}
    {c w : Cursor} {initial : Digest × Array Packed674.Sample} {j : Fin L.length}
    {last : NS} {r : Compact.Result} {e : Execution} {eq : Equation}
variable {n : Nat} {s : Digest} {q : ByteArray}
attribute [local irreducible] mixInput exactInput Table.complete coordinates
theorem Start.weight_at (h : Start L v π front c w initial last r eq e)
    (tr : Trail L v t n s) (hi : 204 ≤ n) (hist : History L q t) :
    firstWeightAt t = (startWeight r front eq,(startState r front eq e initial).target.toE2) :=
  first_weight tr hi hist h.clean h.view h.before h.buf h.stop h.drive h.cap h.empty h.run h.history

theorem Start.middle_input (h : Start L v π front c w initial last r eq e)
    (tr : Trail L v t n s) (hi : 255 ≤ n) (hist : History L q t) (u : Assignment keys) :
    mixInput (Table.complete L u) 0 1 firstWeightAt t (groupSeg e.first.groupStart e.i).query =
      exactInput e.first (startWeight r front eq) := by
  obtain ⟨_,_,_,_,_,_,first,_⟩ := h.run.stages
  refine tr.mix_input hist h.clean h.ver h.view (k := 0) (l := 1) (o := 5992) (by decide) (by decide)
    schedule_fit.first h.history.first h.history.cs₀ first (by decide) (completed_points L u 0)
    (le_trans (by decide) hi) (le_trans (by decide) hi) h.history.left.group
    (le_trans (by decide) hi) h.history.left.beforeDraw ?_ ?_
  · exact tr.seed_samples h.clean h.view (by change 32 < n; omega) h.seed h.before h.buf
  · exact h.weight_at tr (by omega) hist

theorem Start.middle_at (h : Start L v π front c w initial last r eq e)
    (tr : Trail L v t n s) (hi : 256 ≤ n) (hist : History L q t) (u : Assignment keys) :
    middleWeightAt (Table.complete L u) t = (weight₁ e (startWeight r front eq),e.a.2.1.toE2) := by
  obtain ⟨_,_,_,_,ea,_,first,_⟩ := h.run.stages
  rw [ea]
  exact tr.next_weight hist h.clean first hi h.history.middle.state (h.middle_input tr (by omega) hist u)

theorem Start.last_input (h : Start L v π front c w initial last r eq e)
    (tr : Trail L v t n s) (hi : 307 ≤ n) (hist : History L q t) (u : Assignment keys) :
    mixInput (Table.complete L u) 1 2 (middleWeightAt (Table.complete L u)) t
      (groupSeg e.middle.groupStart e.j).query = exactInput e.middle (weight₁ e (startWeight r front eq)) := by
  obtain ⟨_,_,_,_,ea,_,first,middle,_⟩ := h.run.stages
  refine tr.mix_input hist h.clean h.ver h.view (k := 1) (l := 2) (o := 11120) (by decide) (by decide)
    schedule_fit.middle h.history.middle h.history.cs₁ middle (by decide) (completed_points L u 1)
    (le_trans (by decide) hi) (le_trans (by decide) hi) h.history.right.group
    (le_trans (by decide) hi) h.history.right.beforeDraw ?_ ?_
  · exact tr.after_seed (p := Policy.seedAt 1) h.clean (lt_of_lt_of_le (by decide) hi)
      first h.history.left.beforeDraw h.history.left.draw
  · have hw := h.middle_at tr (by omega) hist u
    rw [ea] at hw
    exact hw

theorem Start.last_at (h : Start L v π front c w initial last r eq e)
    (tr : Trail L v t n s) (hi : 308 ≤ n) (hist : History L q t) (u : Assignment keys) :
    lastWeightAt (Table.complete L u) t = (weight₂ e (startWeight r front eq),e.b.2.1.toE2) := by
  obtain ⟨_,_,_,_,_,eb,_,middle,_⟩ := h.run.stages
  rw [eb]
  exact tr.next_weight hist h.clean middle hi h.history.last.state (h.last_input tr (by omega) hist u)
end
end Packed674.Columns14.Transcript

end

/-! ## Posted -/

section
namespace Packed674.Columns14.Transcript
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece View queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Lvm.Replay Lvm6.V Lvm6.Subfield32.Snd Lvm6.Subfield32.Fast
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front Adaptive PackedTable Table BEEP.Grid
open Packed674.Wire
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
variable {L t : Log} {π front v : Proof} {u : Assignment keys}
    {c w : Cursor} {initial : Digest × Array Packed674.Sample} {j : Fin L.length}
    {last : NS} {r : Compact.Result} {e : Execution} {eq : Equation}
attribute [local irreducible] Table.complete coordinates startWeight weight₁ weight₂

theorem Start.posts (h : Start L v π front c w initial last r eq e)
    (roots : Roots L initial e) (u : Assignment keys) :
    let a := Table.complete L u
    let W := startWeight r front eq
    Policy.Posted route a L roots.j₀ 0 (Reader.state (startState r front eq e initial)) e.first.block W ∧
    Policy.Posted route a L roots.j₁ 1 e.a e.middle.block (weight₁ e W) ∧
    Policy.Posted route a L roots.j₂ 2 e.b e.last (weight₂ e W) := by
  intro A W
  obtain ⟨a,b,m,n,ea,eb,first,middle,final⟩ := h.run.stages
  have hv : 17888 ≤ v.size := by rw [h.view.size]; exact h.view.hp
  obtain ⟨_,_,f₀,_⟩ := first.link
  obtain ⟨_,_,f₁,_⟩ := middle.link
  obtain ⟨_,_,_,f₂,_⟩ := final.fold
  obtain ⟨⟨_,s₁,pin₁⟩,⟨_,s₂,pin₂⟩⟩ := h.run.seeds
  have m₁ := roots.middle
  have m₂ := roots.last
  rw [ea] at s₁ m₁
  rw [eb] at s₂ m₂
  constructor
  · refine post_layer (k := 0) (st := Reader.state (startState r front eq e initial)) (cur := e.v) (b := e.first.block) h.clean h.ver hv h.seed first.seedQuery h.before h.history.first.state
      (by simp [h.history.first.pending]) f₀ roots.first firstWeightAt W (fun _ => rfl) ?_ ?_
    · intro t tr
      exact tr.seed_samples h.clean h.view (by decide) h.seed h.before h.buf
    · intro t tr hist
      exact h.weight_at tr le_rfl hist
  constructor
  · rw [ea]
    refine post_layer (k := 1) (st := Reader.state a) (cur := e.i) (b := e.middle.block) h.clean h.ver hv s₁ pin₁ h.history.left.beforeDraw h.history.middle.state
      (by simp [h.history.middle.pending]) f₁ m₁ (middleWeightAt A) (weight₁ e W) (fun _ => rfl) ?_ ?_
    · intro t tr
      exact tr.after_seed (p := Policy.seedAt 1) h.clean (by decide) first
        h.history.left.beforeDraw h.history.left.draw
    · intro t tr hist
      have hw := h.middle_at tr le_rfl hist u
      rw [ea] at hw
      exact hw
  · rw [eb]
    refine post_layer (k := 2) (st := Reader.state b) (cur := e.j) (b := e.last) h.clean h.ver hv s₂ pin₂ h.history.right.beforeDraw h.history.last.state
      (by simp [h.history.last.pending]) f₂ m₂ (lastWeightAt A) (weight₂ e W) (fun _ => rfl) ?_ ?_
    · intro t tr
      exact tr.after_seed (p := Policy.seedAt 2) h.clean (by decide) middle
        h.history.right.beforeDraw h.history.right.draw
    · intro t tr hist
      have hw := h.last_at tr le_rfl hist u
      rw [eb] at hw
      exact hw
end
end Packed674.Columns14.Transcript

end

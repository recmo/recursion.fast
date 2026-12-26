import ColumnPosted
import ColumnLaw
import ColumnSubmission
import ColumnQuota

/-! ## LastRecovery -/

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
open scoped NNReal
variable {pi : Proof}
attribute [local irreducible] Table.complete coordinates Seed.select weight₁ weight₂
  terminalPoly BEEP.projected
theorem Start.last_equations (h : Start L v π front c w initial last r eq e) :
    Seed.Equations L 2 e.b e.last (weight₂ e (startWeight r front eq))
      (terminalPoly (terminalPad e.poly 101)) ∧ e.last.first.data.cs = e.b.1.2.toList := by
  obtain ⟨_,b,_,_,_,eb,_,_,final⟩ := h.run.stages
  obtain ⟨_,ss,high,fold,_,poly,checks⟩ := final.fold
  rw [eb]
  have target : BEEP.projected e.last (weight₂ e (startWeight r front eq))
      (terminalPoly (terminalPad e.poly 101)) = e.z.2.1.toE2 :=
    endpoint (r.mle (hdrView P17B (hdrBytesB front))) h.run h.check
  refine ⟨⟨fold.seen,fold.probes,?_,target.trans fold.claim.symm⟩,fold.input⟩
  rw [fold.output]
  refine terminal_passes (poly := terminalPad e.poly 101) (by rw [terminalPad,Array.size_ofFn]) (Array.all_eq_true.mpr ?_)
  intro p hp
  rw [Execution.poly,poly]
  exact checks _ (Array.getElem_mem hp)

theorem Start.recover_last (h : Start L v π front c w initial last r eq e)
    (roots : Roots L initial e) (bytes : Reader.Bytes pi initial e)
    (width : LeafReader) (safe : ¬Packed674.Late.Bad L) (size : L.length ≤ logCap)
    (cost : bindingCost Binding.retro L < 1) (sel : Selected route.events L u)
    (vis : Input.AllVisible (roots.visible bytes) u) :
    let T := pick 2 L roots.j₂ e.b.1 u
    weight₂ e (startWeight r front eq) T = e.b.2.1.toE2 ∧
      Input.LayerFacts pi L 2 e.last e.poly (terminalPoly (terminalPad e.poly 101)) T := by
  obtain ⟨_,b,_,_,_,eb,_,_,final⟩ := h.run.stages
  obtain ⟨t,dh,poly⟩ := final_draw_history h.view final h.history.last h.ver
  obtain ⟨_,auth⟩ := final.auth
  rw [← show e.b.1 = b.next from congrArg Prod.fst eb] at auth
  obtain ⟨_,seed,_⟩ := h.run.seeds.2
  obtain ⟨equations,cs⟩ := h.last_equations
  have post := (h.posts roots u).2.2
  have result := dh.recover (k := 2) (st := e.b) (b := e.last) h.clean safe size cost sel seed
    h.history.right.beforeDraw post h.history.cs₂ (terminalPoly (terminalPad e.poly 101))
    (fun _ _ _ _ => by
      change terminalPoly (terminalPad (terminalAt t) 101) = _
      rw [poly]; rfl)
    auth width (fun ne => False.elim (ne rfl))
    (fun _ z => eval132_spec z _ (by rw [terminalPad,Array.size_ofFn])) equations
    bytes.root₂ bytes.high₂ 0 (Input.polynomial_last _ _) (roots.unhide bytes vis).2.2
  unfold selectedMessage at result
  rw [cs] at result
  exact result
end
end Packed674.Columns14.Transcript

end

/-! ## EarlyRecovery -/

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
open scoped NNReal
variable {pi : Proof} {k l : Fin 3} {st z : Reader.PartialOpening} {i d p b : Cursor}
  {f : Early} {W : Weight} {idx : Fin L.length}

attribute [local irreducible] Table.complete coordinates Seed.select full interleaved BEEP.projected
  switchEvent mixInput exactInput
theorem recover_early (clean : ¬FullBad L) (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (width : LeafReader) (safe : ¬Packed674.Late.Bad L) (size : L.length ≤ logCap)
    (cost : bindingCost Binding.retro L < 1) (sel : Selected route.events L u)
    (run : Reader.EarlyAt L k l st z i d c w f) (early : k ≠ 2)
    (seed : Seeded L k st.next p b) (atSeed : At L v (Policy.seedAt k+30) b.st)
    (posted : Policy.Posted route (Table.complete L u) L j k (Reader.state st) f.block W)
    (cap : Captured L v (Policy.blockAt k) f.block.challenges)
    (rootBytes : Input.RootBytes k pi st.next.1) (highBytes : Input.HighBytes k pi f.tail)
    (prior : Log → Weight × E2)
    (post : route.mix (Table.complete L u) (primary (Table.complete L u)) l = laterMix (Table.complete L u) k l prior)
    (poly : polynomials (Table.complete L u) k = earlyPolyAt k l (coordinates (Table.complete L u) l))
    (index : Policy.drawAt k = Policy.seedAt l+30+1)
    (late : Policy.seedAt l+30 < Policy.mixAt l)
    (a : At L v (Policy.seedAt l+30) f.request.cursor.st)
    (draw : At L v (Policy.seedAt l+30+1) f.request.state)
    (g : At L v (Policy.mixAt l) f.groupStart.st)
    (entry : RootEntry (tree l) L z.next.1 idx)
    (input : ∀ t, Trail L v t (Policy.mixAt l) f.groupStart.st → History L (groupSeg f.groupStart w).query t →
      mixInput (Table.complete L u) k l prior t (groupSeg f.groupStart w).query = exactInput f W)
    (ignore : IgnoresTail (97*2^(Input.shift k)) W)
    (next : Columns14.transmit (Input.shift k) l f.block W f.r f.samples (pick l L idx z.next u) =
      z.target.toE2)
    (visible : Packet.HiddenOK k (L.take (j.val+1)) L st.next.1 (Table.complete L u) f.block
      (full (Input.shift k) (interleaved l (pick l L idx z.next u)) f.tail)) :
    let T := pick k L j st.next u
    W T = st.target.toE2 ∧ Input.LayerFacts pi L k f.block f.tail
      (full (Input.shift k) (interleaved l (pick l L idx z.next u)) f.tail) T := by
  let T := pick l L idx z.next u
  let P := full (Input.shift k) (interleaved l T) f.tail
  have ne : (tree k == .last) = false := by fin_cases k <;> first | decide | contradiction
  have outside := switch_clear14 clean ver sel prior W post run width ne late a draw g entry input
  have shift : (if tree k == .first then 8 else 4) = Input.shift k := by fin_cases k <;> decide
  have htarget := congrArg Reader.PartialOpening.target run.claim
  simp only [Reader.advanceClaim,shift] at htarget
  rw [htarget] at next
  obtain ⟨eq,holds,rows⟩ := Columns14.lower_unbatch (Input.shift k) (by fin_cases k <;> decide)
    (by fin_cases k <;> decide) l f.block W ignore T f.r f.y f.tail st.terms f.ss f.rows outside next
  obtain ⟨_,_,fold,_⟩ := run.link
  have equations : Seed.Equations L k (Reader.state st) f.block W P :=
    ⟨fold.seen,fold.probes,by rw [fold.output]; exact holds,eq.trans fold.claim.symm⟩
  obtain ⟨t,dh⟩ := early_draw_history (req := f.request) early (by rw [index]; exact draw) ver
  have fixed : ∀ pre tail, L = pre ++ tail → History pre f.request.query t →
      polynomials (Table.complete L u) k pre t = P := by
    intro pre tail he hp
    obtain ⟨s,tr⟩ := dh.past
    rw [Machine.Chain.drawPast,drawSpan,ite_eq_right early,ite_eq_right early] at tr
    rw [poly]
    exact tr.earlyPolyAt clean (by rw [index]; omega) run a draw entry _ he hp
  have result := dh.recover (k := k) (st := Reader.state st) (b := f.block) clean safe size cost sel
    seed atSeed posted cap P fixed run.auth width (fun _ => rows) (by simp [beq_eq_false_iff_ne.mp ne])
    equations rootBytes highBytes (interleaved l T) (Input.polynomial_early k early _ _) visible
  unfold selectedMessage at result
  rw [fold.input] at result
  exact result
end
end Packed674.Columns14.Transcript

end

/-! ## Rows -/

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
open scoped NNReal
variable {pi : Proof}
attribute [local irreducible] Table.complete coordinates Seed.select full interleaved BEEP.projected
  switchEvent mixInput exactInput pick

theorem Start.recover_middle (h : Start L v π front c w initial last r eq e)
    (roots : Roots L initial e) (bytes : Reader.Bytes pi initial e)
    (width : LeafReader) (safe : ¬Packed674.Late.Bad L) (size : L.length ≤ logCap)
    (cost : bindingCost Binding.retro L < 1) (sel : Selected route.events L u)
    (vis : Input.AllVisible (roots.visible bytes) u)
    (value : weight₂ e (startWeight r front eq) (pick 2 L roots.j₂ e.b.1 u) = e.b.2.1.toE2) :
    let T := pick 1 L roots.j₁ e.a.1 u
    weight₁ e (startWeight r front eq) T = e.a.2.1.toE2 ∧
      Input.LayerFacts pi L 1 e.middle.block e.middle.tail
        (full 4 (interleaved 2 (pick 2 L roots.j₂ e.b.1 u)) e.middle.tail) T := by
  obtain ⟨a,b,m,n,ea,eb,first,middle,final⟩ := h.run.stages
  obtain ⟨_,seed,_⟩ := h.run.seeds.1
  have post := (h.posts roots u).2.1
  have entry := roots.last
  have hidden := (roots.unhide bytes vis).2.1
  have root := bytes.root₁
  rw [ea] at seed post root
  rw [eb] at entry value
  rw [ea,eb] at hidden ⊢
  refine recover_early (k := 1) (l := 2) (st := a) (z := b) (j := roots.j₁)
    h.clean h.ver width safe size cost sel middle (by decide) seed h.history.left.beforeDraw post
    h.history.cs₁ root bytes.high₁ (middleWeightAt (Table.complete L u)) rfl rfl rfl (by decide)
    h.history.right.beforeDraw h.history.right.draw h.history.right.group entry
    (fun _ tr hist => h.last_input tr le_rfl hist u) ?_ value hidden
  exact switch_ignores (n := 1552) (b := 11) (by decide) (by decide) _ _ _

theorem Start.recover_first (h : Start L v π front c w initial last r eq e)
    (roots : Roots L initial e) (bytes : Reader.Bytes pi initial e)
    (width : LeafReader) (safe : ¬Packed674.Late.Bad L) (size : L.length ≤ logCap)
    (cost : bindingCost Binding.retro L < 1) (sel : Selected route.events L u)
    (vis : Input.AllVisible (roots.visible bytes) u)
    (value : weight₁ e (startWeight r front eq) (pick 1 L roots.j₁ e.a.1 u) = e.a.2.1.toE2) :
    let T := pick 0 L roots.j₀ initial u
    startWeight r front eq T = (startState r front eq e initial).target.toE2 ∧
      Input.LayerFacts pi L 0 e.first.block e.first.tail
        (full 8 (interleaved 1 (pick 1 L roots.j₁ e.a.1 u)) e.first.tail) T := by
  obtain ⟨a,b,m,n,ea,eb,first,middle,final⟩ := h.run.stages
  have post := (h.posts roots u).1
  have entry := roots.middle
  have hidden := (roots.unhide bytes vis).1
  rw [ea] at entry value hidden ⊢
  refine recover_early (k := 0) (l := 1) (st := startState r front eq e initial) (z := a) (j := roots.j₀)
    h.clean h.ver width safe size cost sel first (by decide) h.seed h.before post
    h.history.cs₀ bytes.root₀ bytes.high₀ firstWeightAt rfl rfl rfl (by decide)
    h.history.left.beforeDraw h.history.left.draw h.history.left.group entry
    (fun _ tr hist => h.middle_input tr le_rfl hist u) ?_ value hidden
  exact Columns14.front_ignores _

theorem Start.rows (h : Start L v π front c w initial last r eq e)
    (roots : Roots L initial e) (bytes : Reader.Bytes pi initial e)
    (expand : Front.expand pi = some front) (history : Input.Captured pi L e)
    (width : LeafReader) (safe : ¬Packed674.Late.Bad L) (size : L.length ≤ logCap)
    (cost : bindingCost Binding.retro L < 1) (sel : Selected route.events L u)
    (vis : Input.AllVisible (roots.visible bytes) u) : RowsRecovered L pi := by
  obtain ⟨v₂,f₂⟩ := h.recover_last roots bytes width safe size cost sel vis
  obtain ⟨v₁,f₁⟩ := h.recover_middle roots bytes width safe size cost sel vis v₂
  obtain ⟨v₀,f₀⟩ := h.recover_first roots bytes width safe size cost sel vis v₁
  refine ⟨front,pick 0 L roots.j₀ initial u,pick 1 L roots.j₁ e.a.1 u,pick 2 L roots.j₂ e.b.1 u,
    e,expand,?_,history,f₂,f₁,f₀⟩
  exact h.finish roots.first sel (T := pick 0 L roots.j₀ initial u) (by rw [pick]) v₀
end
end Packed674.Columns14.Transcript

end

/-! ## Certificate -/

section
namespace Packed674.Columns14
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.UnifiedPot Machine Lvm.Bip
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Policy.potential bindingCost

/-- The probability law holds for every choice of pre-response events.
The terminal decoder must use those same events when recovering a witness. -/
theorem certificate_of_decoder (e : Policy.Events)
    (decoded : ∀ vk, Recovered (fun L => BadOff L ∨ Packed674.Late.Bad L)
      (Policy.potential e (bindingCost Binding.retro)) vk) :
    CertificateR XB.declared6B submission := by
  refine certificate_of_recovery (load_budget Binding.small) (Policy.law e) (fun vk => intermediate vk) ?_
  intro vk L c pi cap clean valid budget
  unfold FiatShamir.combined at budget
  exact finish_of_recovered (decoded vk) L c pi cap clean valid (lt_of_le_of_lt le_self_add budget)

attribute [local irreducible] Transcript.route Front.expand Input.restore
  Packed674.Wire.seed Compact.capture Compact.eval Front.schedule

theorem decoded14 (width : Transcript.LeafReader) (vk : Digest) :
    Recovered (fun L => BadOff L ∨ Packed674.Late.Bad L)
      (Policy.potential Transcript.route.events (bindingCost Binding.retro)) vk := by
  apply recovered_of_rows
  intro L c pi size no clean _ _ flag executed
  obtain ⟨_,_,logical,front,a,st,u,initial,last,r,eq,e,_,expand,_,hdr,first,second,anchor,
    seeded,view,_,_,walk,_,empty,live,capture,run,bytes,stop,history,inputs,_,_,check⟩ := executed
  have uniq : (L.map Prod.fst).Nodup := Classical.byContradiction fun bad => clean (.inl bad)
  obtain ⟨before,buf⟩ := Transcript.first_seed view uniq first second seeded
  let cursor : Packed674.Wire.Cursor :=
    {pi := logical,st,k := Front.packedSize,path := Front.packedSize+13768}
  have start : Transcript.Start L (Machine.Chain.virtual logical front) logical front cursor u initial last r eq e :=
    ⟨clean,view,view.version hdr,flag,live,⟨seeded,anchor⟩,by change 0+72 ≤ queryCap; decide,
      before,buf,stop,walk,capture,empty,run,history,check⟩
  obtain ⟨roots⟩ := start.roots width
  exact ⟨roots.visible bytes,fun cost _ vis sel =>
    start.rows roots bytes expand inputs width (fun bad => no (.inr bad)) size cost sel vis⟩

theorem certificate_at_width (width : Layer.first.payloadSize = 224) :
    CertificateR XB.declared6B submission :=
  certificate_of_decoder Transcript.route.events (decoded14 (Transcript.leafReader_of_width width))

end Packed674.Columns14

end

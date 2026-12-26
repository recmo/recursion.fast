import ColumnCoverage

/-! ## SwitchPost -/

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
open Packed674.Wire Recovery Adaptive PackedTable Table Polynomial
open Machine.Chain (through through_history four)
open Machine.Chain (Four replayFour summary blockLog_history replayFour_eq)
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Finset
variable {L t : Log} {v π front : Proof} {n o p : Nat} {s : Digest} {q : ByteArray}
  {k l : Fin 3} {st z : Reader.PartialOpening} {i j c w : Cursor} {e : Early}
  {u : Assignment keys}
theorem auth_piece {r : Request} {root : Digest} {b : BEEP.Block} {last : Cursor}
    {poly : Array FE2} {rows : Array Packed674.Sample}
    (clean : ¬FullBad L) (a : At L v (p+30+1) r.state)
    (auth : Reader.AuthAt L (tree k) root b.challenges poly r rows last) :
    piece v (span (p+30)) = r.cursor.pending := by
  obtain ⟨z,_,mem⟩ := a.prev
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => clean (.inr (.inl bad))
  have eq := congrArg Prod.fst (List.inj_on_of_nodup_map nd mem auth.mem rfl)
  change target v (p+30) z = digestBytes r.cursor.st ++ r.cursor.pending at eq
  rw [target,ite_eq_right (by omega)] at eq
  exact (previous_eq eq).2

theorem Trail.after_seed (h : Trail L v t n s) (clean : ¬FullBad L) (hi : p+30 < n)
    (run : Reader.EarlyAt L k l st z i j c w e)
    (a : At L v (p+30) e.request.cursor.st) (b : At L v (p+30+1) e.request.state) :
    Machine.Chain.samplesAt t p = z.next.2 := by
  obtain ⟨_,_,_,_,seed⟩ := run.link
  refine h.samplesAt clean hi seed a ?_
  rw [auth_piece (b := e.block) (k := k) clean b run.auth,
    ← (Packed674.Wire.seed_run seed.source.1 seed.source.2).2.2.2,ByteArray.extract_zero_size]

theorem Trail.earlyPolyAt (h : Trail L v t n s) (clean : ¬FullBad L) (hi : Policy.seedAt l+30 < n)
    (run : Reader.EarlyAt L k l st z i j c w e)
    (a : At L v (Policy.seedAt l+30) e.request.cursor.st)
    (b : At L v (Policy.seedAt l+30+1) e.request.state)
    {idx : Fin L.length} (entry : RootEntry (tree l) L z.next.1 idx) (x : Position l → Word)
    {pre tail : Log} (eq : L = pre ++ tail) (hist : History pre q t) :
    Transcript.earlyPolyAt k l x pre t =
      full (Input.shift k) (interleaved l (Seed.select x (rowsBefore L l (idx.val+1) z.next.1) z.next.2.toList)) e.tail := by
  have high := h.highAt clean hi.le (z := Reader.state z) run.link a eq hist
  have samples := h.after_seed clean hi run a b
  obtain ⟨_,_,_,_,seed⟩ := run.link
  have msg := h.messageAt clean hi.le seed a eq hist entry rfl x samples
  rw [Transcript.earlyPolyAt,msg,high]
  rfl

def switchLoss (e : Early) (W : Weight) (P : E2[X]) :=
  switchEvent (projected e.block W P - e.y.toE2) P e.samples

theorem switch_price (run : Reader.EarlyAt L k l st z i j c w e) (width : LeafReader)
    (P : E2[X]) (W : Weight) :
    (switchLoss e W P).card * 2^128 ≤ (9+Reader.draws (tree k)) * (2^128)^1 := by
  obtain ⟨_,_,fold,_⟩ := run.link
  obtain ⟨ps,y,_,len,ev⟩ := run.auth.draw
  have evidence : Packed674.Wire.Evidence (tree k) st.next.1 L e.block.challenges #[] ps y #[] e.rows := by
    unfold Reader.EvidenceAt at ev
    split at ev
    next eq => rw [eq]; exact width ev _
    next => exact ev
  refine switch_count _ _ _ _ ?_
  have count := evidence_count evidence
  simp only [Array.size_empty,len] at count
  rw [Early.samples,Array.length_toList,Array.size_append,fold.size]
  omega

theorem group_bounds (run : Reader.EarlyAt L k l st z i j c w e) (early : (tree k == .last) = false) :
    (groupSeg e.groupStart w).query.size ≤ queryCap ∧
    ¬ IsMerkleSize (groupSeg e.groupStart w).query.size := by
  obtain ⟨_,auth⟩ := run.auth.run
  obtain ⟨file,pos,buf,_⟩ := counters early run.auth.anchor auth
  have sz := (group_ok run.group).1
  have aligned : Reader.draws (tree k)*rowBytes (tree k) % 8 = 0 := by fin_cases k <;> decide
  have limit : Reader.draws (tree k)*rowBytes (tree k) ≤ 5376 := by fin_cases k <;> decide
  simp only [groupSeg,ByteArray.size_append,ByteArray.size_extract,buf,
    show (digestBytes e.groupStart.st).size = 32 from e.groupStart.st.size_toArray]
  rw [file] at sz ⊢
  constructor
  · unfold queryCap; omega
  · apply not_merkle_of_aligned; omega

attribute [local irreducible] route Table.complete coordinates switchLoss mixInput exactInput
  switchEvent BEEP.projected full interleaved Seed.select priceSwitch

theorem assigned_group {a : Assignment keys} {r : FE2} {price : Nat}
    (run : Success L (group price) c r w) (clean : ¬FullBad L)
    (live : (book (Policy.plans route.events a (primary a)) L).failed = false)
    (hist : History L (groupSeg c w).query t) (len : t.length = Policy.mixAt l)
    (sep : ¬ IsMerkleSize (groupSeg c w).query.size)
    (bad : Finset (Fin 1 → E2)) (bound : bad.card * 2^128 ≤ price * (2^128)^1)
    (fixed : ∀ pre tail, L = pre ++ tail → History pre (groupSeg c w).query t →
      (route.mix a (primary a) l pre (groupSeg c w).query t).val = Test.fields price bad bound) :
    (fun _ => r.toE2) ∉ bad := by
  obtain ⟨observed,field⟩ := group_observed run
  rw [← field]
  refine Segment.clear observed clean live ?_
  refine History.fields (n := 0) (s := groupSeg c w) hist clean
    (Policy.issue route.events a (primary a)) price bad sep bound ?_
  intro pre tail eq
  have hp := hist.prefix clean eq
  rw [List.append_assoc] at eq
  rw [route.hit a (primary a) (.mix l) (by simp) _ _ _ len]
  exact congrArg Test.run (fixed _ _ eq hp)


theorem laterMix_eq {pre : Log} {prior : Log → Weight × E2} {W : Weight} {P : E2[X]}
    (ready : mixInput u k l prior t q = exactInput e W)
    (result : earlyPolyAt k l (coordinates u l) pre t = P)
    (price : (switchLoss e W P).card * 2^128 ≤ (9+Reader.draws (tree k)) * (2^128)^1) :
    (laterMix u k l prior pre q t).val = Test.fields (9+Reader.draws (tree k)) (switchLoss e W P) price := by
  let test := fun (a : MixInput) (p : E2[X]) =>
    priceSwitch (9+Reader.draws (tree k)) (switchEvent (a.proj p - a.y) p a.samples)
  unfold exactInput at ready
  unfold switchLoss at price ⊢
  exact (congrArg₂ test ready result).trans (priceSwitch_eq _ _ price)

theorem switch_clear14 (clean : ¬FullBad L) (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (sel : Selected route.events L u) (prior : Log → Weight × E2) (W : Weight)
    (post : route.mix (Table.complete L u) (primary (Table.complete L u)) l = laterMix (Table.complete L u) k l prior)
    (run : Reader.EarlyAt L k l st z i j c w e) (width : LeafReader)
    (early : (tree k == .last) = false) (late : Policy.seedAt l+30 < Policy.mixAt l)
    (a : At L v (Policy.seedAt l+30) e.request.cursor.st)
    (b : At L v (Policy.seedAt l+30+1) e.request.state)
    (g : At L v (Policy.mixAt l) e.groupStart.st)
    {idx : Fin L.length} (entry : RootEntry (tree l) L z.next.1 idx)
    (input : ∀ t, Trail L v t (Policy.mixAt l) e.groupStart.st → History L (groupSeg e.groupStart w).query t →
      mixInput (Table.complete L u) k l prior t (groupSeg e.groupStart w).query = exactInput e W) :
    let T := Seed.select (coordinates (Table.complete L u) l) (rowsBefore L l (idx.val+1) z.next.1) z.next.2.toList
    (fun _ => e.r.toE2) ∉ switchLoss e W (full (Input.shift k) (interleaved l T) e.tail) := by
  intro T
  let seg := groupSeg e.groupStart w
  obtain ⟨cap,sep⟩ := group_bounds run early
  let buf := e.groupStart.pending ++ e.groupStart.pi.extract e.groupStart.k (e.groupStart.k+8)
  obtain ⟨t,hist,tr⟩ := g.trail_for (by omega) ver buf cap
  change History L seg.query t at hist
  let A := Table.complete L u
  let P := full (Input.shift k) (interleaved l T) e.tail
  have ready := input _ tr hist
  have price := switch_price run width P W
  refine assigned_group (l := l) run.group clean (sel.1 (primary A)) hist tr.len sep
    (switchLoss e W P) price ?_
  intro pre tail eq hp
  have result := tr.earlyPolyAt clean late run a b entry (coordinates A l) eq hp
  rw [post]
  exact laterMix_eq ready result price
end
end Packed674.Columns14.Transcript

end

/-! ## Endpoint -/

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
open Packed674.Wire Lvm6.V Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir

variable {L : Log} {i j c w : Cursor} {e : Execution} {eq : Equation}
  {goal : FE2} {initial : Digest × Array Packed674.Sample}

def weight₁ (e : Execution) (W : Weight) :=
  Columns14.transmit 8 1 e.first.block W e.first.r e.first.samples

def weight₂ (e : Execution) (W : Weight) :=
  Columns14.transmit 4 2 e.middle.block (weight₁ e W) e.middle.r e.middle.samples

theorem terms_fold (alphas poly : Array FE2) (ts : Array Term) (y : FE2) :
    (ts.foldl (fun t term => t + term.final alphas poly) y).toE2 =
      y.toE2 + finalSum alphas poly ts := by
  rw [← Array.foldl_toList,finalSum]
  generalize ts.toList = xs
  induction xs generalizing y with
  | nil => simp
  | cons a xs ih => rw [List.foldl_cons,ih,FE2.toE2_add,List.map_cons,List.sum_cons,add_assoc]

theorem pad_twice (p : Array FE2) : terminalPad (terminalPad p 101) 97 = terminalPad p 97 := by
  unfold terminalPad
  apply congrArg (Array.ofFn (n := 132))
  funext i
  split
  next h =>
    rw [getElem!_pos _ _ (by rw [Array.size_ofFn]; omega),Array.getElem_ofFn]
    simp only [ite_eq_left (show i.val < 101 by omega)]
  next => rfl

theorem endpoint_data (run : Reader.Run L i j c goal initial eq e) :
    eq.alphas.toList = e.first.block.alphas ++ e.middle.block.alphas ++ e.last.alphas ∧
    eq.poly = (terminalPad e.poly 97).extract 0 128 ∧
    eq.required.toE2 = e.z.2.1.toE2 + finalSum eq.alphas (terminalPad e.poly 97)
      (Columns14.mix 4 e.middle.r e.middle.tail e.middle.y
        (Columns14.mix 8 e.first.r e.first.tail e.first.y #[] e.first.samples).2.1 e.middle.samples).2.1 := by
  obtain ⟨a,b,m,n,_,_,first,middle,last⟩ := run.stages
  have ha := congrArg Reader.PartialOpening.alphas first.claim
  have hb := congrArg Reader.PartialOpening.alphas middle.claim
  have ta := congrArg Reader.PartialOpening.terms first.claim
  have tb := congrArg Reader.PartialOpening.terms middle.claim
  simp only [Reader.advanceClaim,Reader.start] at ha hb ta tb
  have alphas : (b.alphas ++ e.last.challenges.map Prod.fst).toList =
      e.first.block.alphas ++ e.middle.block.alphas ++ e.last.alphas := by
    rw [hb,ha,Array.toList_append,Array.toList_append,Array.toList_append,Array.toList_empty,List.nil_append]
    simp only [Array.toList_map,BEEP.Block.challenges,List.map_cons,List.map_nil]; rfl
  rw [last.publicEq]
  simp only [Reader.equation,pad_twice,Execution.poly]
  refine ⟨alphas,trivial,?_⟩
  rw [terms_fold,tb,ta]
  rfl

theorem endpoint {cl : FClaim} (mle : Ring.Claim.Mle 21 cl.dec)
    (run : Reader.Run L i j c goal initial eq e) (check : project14 cl eq = eq.required) :
    projected e.last (weight₂ e (initialWeight cl eq.lambda.toE2))
      (terminalPoly (terminalPad e.poly 101)) = e.z.2.1.toE2 := by
  obtain ⟨ha,low,required⟩ := endpoint_data run
  have hp : 128 ≤ (terminalPad e.poly 97).size := by simp [terminalPad]
  have size : 97 ≤ eq.poly.size := by rw [low,Array.size_extract]; omega
  have len : eq.alphas.toList.length = 12 := by rw [ha]; simp [BEEP.Block.alphas]
  have result := project14_spec cl mle eq len size
  rw [check,ha,low] at result
  have front : projected e.first.block (initialWeight cl eq.lambda.toE2)
      (baseView e.middle.block e.last (terminalPad e.poly 97)) = eq.required.toE2 := by
    rw [result,initial_eq,projected_expand,frontWeight_apply]
    refine sum_congr rfl fun i _ => ?_
    have hi : i.val/4096 < 128 := by have hi : i.val < 524288 := i.isLt; omega
    rw [lane_view,extract_high _ hp _ hi]
  rw [weight₂,weight₁,Columns14.terminal_eq,Columns14.terminal_projection _ _ _ _ _ _
    e.first.y e.middle.y e.first.tail e.middle.tail _ _ _ _ ha,front,required,add_assoc,
    CharTwo.add_self_eq_zero,add_zero]
end
end Packed674.Columns14.Transcript

end

/-! ## Grid -/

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
variable {L t more pre tail : Log} {q : ByteArray} {π front v : Proof} {u : Assignment keys}
    {c w : Cursor} {initial : Digest × Array Packed674.Sample} {j : Fin L.length}

theorem header_read (view : View π front v) (tr : Trail L v t 32 w.st) :
    BEEP.Grid.header (more ++ t) = hdrView P17B (hdrBytesB front) := by
  obtain ⟨d,y,get,_⟩ := tr.data 1 (by decide)
  have size : (digestBytes d).size = 32 := d.size_toArray
  rw [BEEP.Grid.header,queryAt,BEEP.Grid.lookup tr.len _ (by decide),get,Option.getD_some,target,ite_eq_right (by decide)]
  change hdrView P17B (bl ((digestBytes d ++ _).extract 32 872)) = _
  rw [piece,schedule_fit.header]
  change hdrView P17B (bl ((digestBytes d ++ v.extract 0 840).extract 32 872)) = _
  rw [view.header,ByteArray.extract_append_right_exact _ _ _ _ size.le,size]
  change hdrView P17B (bl ((front.extract 0 840).extract 0 840)) = _
  rw [ByteArray.extract_extract]; rfl
theorem buffer_read (len : t.length = 32) (size : w.pending.size = 96)
    (eq : ∃ b : ByteArray, (more.headD (q,default)).1 = digestBytes w.st ++ (w.pending ++ b)) :
    seedBuffer ((q,default)::(more.reverse ++ t)) 2 = w.pending := by
  obtain ⟨b,hb⟩ := eq
  have hd : (digestBytes w.st).size = 32 := w.st.size_toArray
  rw [seedBuffer,List.reverse_cons,List.reverse_append,List.reverse_reverse,List.append_assoc,
    List.getElem?_append_right (by rw [List.length_reverse,len]),List.length_reverse,len]
  have first : (((more ++ [(q,default)])[0]?).getD default).1 = (more.headD (q,default)).1 := by
    cases more <;> rfl
  change (((more ++ [(q,default)])[0]?).getD default).1.extract 32 128 = _
  rw [first,hb,ByteArray.extract_append_right_exact _ _ _ _ hd.le,hd]
  change (w.pending ++ b).extract 0 96 = _
  rw [ByteArray.extract_append_left_exact _ _ _ _ size.ge,← size,ByteArray.extract_zero_size]


theorem selected_read (clean : ¬FullBad L) (seed : Seeded L 0 initial c w)
    (before : At L v 32 w.st) (entry : RootEntry (tree 0) L initial.1 j)
    (tr : Trail L v t 32 w.st) (eq : L = pre ++ tail) (hist : History pre q (more.reverse ++ t))
    (msg : ∃ b : ByteArray, (more.headD (q,default)).1 = digestBytes w.st ++ (w.pending ++ b)) :
    messageAt 0 (coordinates u 0) pre ((q,default)::(more.reverse ++ t)) =
      Seed.select (coordinates u 0) (rowsBefore L 0 (j.val+1) initial.1) initial.2.toList := by
  obtain ⟨r,hist₀⟩ := earlier hist tr.len
  have data := tr.dataAt clean (by decide) seed before eq hist₀ entry rfl
  have len := (seed_run seed.source.1 seed.source.2).2.2.2
  obtain ⟨seg,_,_,_,fin,samples,_⟩ := seed_capture seed.source.1 seed.source.2
  have ds₀ := tr.drawsAt clean fin before (by decide)
  have ss : samplesAt ((q,default)::(more.reverse ++ t)) 2 = initial.2 := by
    have ds := draws_read (more := (q,default)::more.reverse) tr.len
    change drawsAt ((q,default)::(more.reverse ++ t)) 2 30 = _ at ds
    rw [samplesAt,buffer_read tr.len len msg,ds,ds₀,samples]
  rw [messageAt,show Policy.seedAt 0 = 2 from rfl,ss]
  have same := data_read (pre := pre) (more := (q,default)::more.reverse) tr.len
  change dataAt pre ((q,default)::(more.reverse ++ t)) 0 = dataAt pre t 0 at same
  rw [same,data]

theorem grid_issue (a : Assignment keys) (i : Fin (maskLimit a)) (lo : 32 ≤ t.length) (hi : t.length < 203) :
    Policy.issue route.events a i pre q t = (grid a pre q t).val := by
  have free : ¬ ∃ x : Charge, Policy.slot x = t.length := by
    rintro ⟨x,h⟩
    have bound : ∀ x : Charge, Policy.slot x < 32 ∨ 203 ≤ Policy.slot x := by
      intro b
      cases b <;> decide +revert
    have := bound x
    omega
  have notDraw : ¬ ∃ k, Policy.drawAt k = t.length := by
    rintro ⟨k,h⟩
    exact free ⟨.draw k,h⟩
  rw [Policy.issue,dite_eq_right notDraw]
  simp only [Policy.Route.events,dite_eq_right free]
  rfl

attribute [local irreducible] groups parse BEEP.Grid.header messageAt Seed.select recover extend extract
theorem grid_start (clean : ¬FullBad L) (seed : Seeded L 0 initial c w)
    (view : View π front v) (before : At L v 32 w.st) (entry : RootEntry (tree 0) L initial.1 j)
    (tr : Trail L v t 32 w.st) (i : Fin (maskLimit u))
    {x : Hdr} (hx : x = hdrView P17B (hdrBytesB front))
    {s : Stack} (hs : s = recover (extend (extract (Seed.select (coordinates u 0)
      (rowsBefore L 0 (j.val+1) initial.1) initial.2.toList))))
    (low : IsLowB s) (st : Packed674.Unified.Terminal.liveOk = true) :
    Fixed (Policy.issue route.events u i) (sampleTest (gridSpec x s low st)) L t groups [] (Front.startState w) := by
  intro more y prefixLog suffix eq hist msg lt
  rw [BEEP.Grid.draws] at lt
  have len := (seed_run seed.source.1 seed.source.2).2.2.2
  have hdrop : (more.reverse ++ t).reverse.drop 32 = more := by
    rw [List.reverse_append,List.reverse_reverse]
    exact (show t.reverse.length = 32 from (List.length_reverse.trans tr.len)) ▸ List.drop_left
  rw [grid_issue _ _ (by rw [List.length_append,List.length_reverse,tr.len]; omega)
    (by rw [List.length_append,List.length_reverse,tr.len]; omega)]
  change parse (BEEP.Grid.choose _ _) groups [] 128 _ _ = _
  rw [hdrop,header_read (more := more.reverse) view tr,← hx,
    selected_read (u := u) clean seed before entry tr eq hist msg,← hs,
    BEEP.Grid.choose,dite_eq_left st,dite_eq_left low,
    show (Front.startState w).buf.size = 96 from len]

theorem front_replay {x : Hdr} {raw : ByteArray} {tr : List NV} {r : Compact.Result}
    (flag : Lvm6.V.flagB = true) (checked : Packed674.Unified.Terminal.liveOk = true)
    (cap : Compact.capture Compact.eval x raw tr = some (r,[])) :
    replayP (frontProgram x) (tr.map (NV.val raw)) = some ((r.claim x).dec,[]) := by
  have fast : Packed674.Unified.Terminal.Grid.Compact.fast Compact.eval
      phiFastPure4 phiFastLeaf4 x raw tr = some (r.claim x,[]) := by
    rw [← Compact.capture_eq,VF.bind,cap]
    rfl
  change frontFast x raw tr = some (r.claim x,[]) at fast
  have rel := tw_front x flag checked raw tr
  rw [fast] at rel
  generalize replayP (frontProgram x) (tr.map (NV.val raw)) = out at rel ⊢
  cases out with
  | none => cases rel
  | some z =>
    cases rel with
    | some e => exact congrArg some (Prod.ext e.1.symm e.2)
end
end Packed674.Columns14.Transcript

end

/-! ## Start -/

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

structure Start (L : Log) (v π front : Proof) (c w : Cursor) (initial : Digest × Array Packed674.Sample)
    (last : NS) (r : Compact.Result) (eq : Equation) (e : Execution) : Prop where
  clean : ¬FullBad L
  view : View π front v
  ver : (piece v (span 1)).data.getD 7 0 = 3
  flag : V.flagB = true
  live : Packed674.Unified.Terminal.liveOk = true
  seed : Seeded L 0 initial c w
  room : c.pending.size + 72 ≤ queryCap
  before : At L v 32 w.st
  buf : w.pending = π.extract 5840 5936
  stop : At L v 203 last.st
  drive : ∀ k : NS → OProg Bool, (k last).runLog L = some true →
      (driveN front [] Front.schedule (Front.startState w) k).runLog L = some true
  cap : Compact.capture Compact.eval (hdrView P17B (hdrBytesB front)) front last.acc.reverse = some (r,[])
  empty : last.buf.isEmpty = true
  run : Reader.Run L c w {w with st := last.st,pending := last.buf}
      (r.outputs (hdrView P17B (hdrBytesB front))).1 initial eq e
  history : HistoryAt L v π e
  check : project14 (r.claim (hdrView P17B (hdrBytesB front))) eq = eq.required

theorem Start.trace (h : Start L v π front c w initial last r eq e) :
    BEEP.Grid.Trace L front (Front.startState w) last (groups.flatMap code) := by
  let k := fun z : NS => OProg.ret (decide (z = last))
  obtain ⟨z,ok,tr⟩ := walk_runs Front.schedule Front.simple_schedule (Front.startState w) k
    (h.drive k (by simp [k,OProg.runLog]))
  simp [k,OProg.runLog] at ok
  subst z
  rwa [grouped] at tr
attribute [local irreducible] route Table.complete coordinates Seed.select recover extend extract
theorem Start.good (h : Start L v π front c w initial last r eq e)
    (entry : RootEntry (tree 0) L initial.1 j) (sel : Selected route.events L u)
    {s : Stack} (hs : s = recover (extend (extract (Seed.select (coordinates (Table.complete L u) 0)
      (rowsBefore L 0 (j.val+1) initial.1) initial.2.toList))))
    (holds : (r.claim (hdrView P17B (hdrBytesB front))).dec.Holds 21 s) :
    Packed674.Unified.Terminal.Grid.Compact.good Compact.columns Packed674.Unified.Terminal.liveLay
      (hdrView P17B (hdrBytesB front)) s := by
  let i := primary (Table.complete L u)
  have low : IsLowB s := by rw [hs]; exact low_recovered _
  obtain ⟨t,hist,tr⟩ := h.before.trail h.ver
  rw [target,ite_eq_right (by decide)] at hist
  have prior := prior_of hist tr.len
  have fixed := grid_start h.clean h.seed h.view h.before entry tr i rfl hs low h.live
  exact BEEP.Grid.finish (f := Policy.issue route.events (Table.complete L u) i) h.clean
    (sel.1 i) low h.live h.trace (seed_run h.seed.source.1 h.seed.source.2).2.2.2 prior fixed
    (front_replay h.flag h.live h.cap) holds
end
end Packed674.Columns14.Transcript

end

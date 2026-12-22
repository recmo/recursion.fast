import PackedExtChainBridge
import PackedExtChainFront
import PackedBEEPLive

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Wire BEEP
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

variable {L : Log} {c t : Cursor} {π front v : Proof} {p o : Nat}

def between (k : Fin 3) (o : Nat) :=
  bridge (o+816+1032) (tree k).extra ((tree k).draws*rowBytes (tree k))

structure Milestones (L : Log) (v π : Proof) (p o : Nat) (k : Fin 3) (z : Wire.State)
    (e : Early) : Prop where
  seed : ∃ w, Success L (Wire.seed (if tree k == .first then .middle else .last)) w z.1 e.request.cursor ∧
    CursorAt L v π (p+17) (o+816) 64 w
  beforeDraw : At L v (p+47) e.request.cursor.st
  draw : At L v (p+48) e.request.state
  group : At L v (p+49+(tree k).extra) e.groupStart.st

theorem early_trace {k : Fin 3} {s z : Wire.State} {e : Early}
    (h : View π front v) (run : EarlyRun L k s z c t e)
    (lo : 6360 ≤ o) (hi : o+816+208+(tree k).draws*rowBytes (tree k)+8 ≤ 18256)
    (early : (tree k == .last) = false) (anchor : Anchored L c.st)
    (fit : Fits p (four (o+1032))) (link : Fits (p+17) (between k o))
    (a : CursorAt L v π p o 0 c) :
    Captured L v p e.block.challenges ∧ Milestones L v π p o k z e ∧ Anchored L t.st ∧
    CursorAt L v π (p+17+(between k o).length) (o+816+208+(tree k).draws*rowBytes (tree k)+8) 0 t := by
  obtain ⟨u,w,fold,read,seeded⟩ := run.seedLink
  obtain ⟨pairs,au⟩ := folds_trace h fold.run lo (by omega) fit a
  obtain ⟨seed,fp,kp,bp⟩ := high_seed h (by omega) (by omega) au read seeded
  have aw : Anchored L w.st := by rw [(take_ok read).2.2.2]; exact (folds_run fold.run anchor).1
  obtain ⟨n,auth⟩ := run.authLink
  obtain ⟨route,before,ft,kt,bt⟩ := auth_route (o := o+816) h (by omega) hi early (seed_run seeded aw).1
    fp kp bp auth run.group
  have both : Route L v (between k o) u.st t.st := by
    unfold between bridge
    rw [List.append_assoc,List.append_assoc]
    rw [List.append_assoc] at route
    exact seed.append route
  refine ⟨pairs,?_,⟨_,run.start.extend _,(group_ok run.group).2.1⟩,both _ link au.state,ft,kt,by simp [bt]⟩
  unfold between bridge at link
  rw [List.append_assoc,List.append_assoc] at link
  have beforeDraw : At L v (p+47) e.request.cursor.st := seed _ link.left au.state
  refine ⟨⟨w,seeded,?_⟩,beforeDraw,?_,?_⟩
  · have empty : u.pending = .empty := by simp [au.pending]
    rw [(take_ok read).2.2.2]
    exact ⟨au.state,au.file,by dsimp only; rw [au.pos],by
      dsimp only; rw [empty,ByteArray.empty_append,(take_ok read).2.1,au.pos,au.file]⟩
  · refine beforeDraw.step link.right.head ?_
    have mem := run.auth.mem
    rw [bp] at mem
    rw [show o+816+1032+104 = o+816+104+1032 by omega,on_disk h _ _ (by omega) (by omega)]
    exact mem
  · have rem := link.right
    rw [← List.append_assoc] at rem
    have result := before _ rem.left beforeDraw
    simp only [List.length_append,List.length_cons,List.length_nil,draws,List.length_replicate] at result
    rwa [show p+49+(tree k).extra = p+47+(0+1+((tree k).extra+1)) by omega]

structure ScheduleFit : Prop where
  header : span 1 = (0,840)
  seed : Fits 2 (draws 840 40 29)
  front : Fits 32 frontSpans
  mix : span 213 = (7392,56)
  first : Fits 214 (four 7448)
  left : Fits 231 (between 0 6416)
  middle : Fits 267 (four 13856)
  right : Fits 284 (between 1 12824)
  last : Fits 319 (four 18472)

theorem schedule_fit : ScheduleFit := by
  have f := fits_all
  unfold schedule at f
  have initialFact : Fits 0 initialSpans := f.left.left.left.left.left.left.left
  have body : Fits 32 frontSpans := f.left.left.left.left.left.left.right
  have a : Fits ((initialSpans ++ frontSpans).length+0) [(7392,56)] := by
    simpa only [Nat.zero_add,Nat.add_zero] using f.left.left.left.left.left.right
  have i : initialSpans.length = 32 := rfl
  have x := lengths.1
  have b := f.left.left.left.left.right
  have d := f.left.left.left.right
  have e := f.left.left.right
  have g := f.left.right
  have k := f.right
  simp only [List.length_append,i,x,Nat.zero_add,Nat.add_zero] at a b d e g k
  exact ⟨initialFact.tail.head,initialFact.tail.tail,body,a.head,b,d,e,g,k⟩

theorem starting {st d : Digest} {u : Cursor} {last : V.NS}
    {initial : Digest × Array Packed674.Sample} {e : Execution} {goal : FE2} {eq : Equation}
    (h : View π front v) (uniq : (L.map Prod.fst).Nodup) (first : (V.q0Q,d) ∈ L)
    (second : (digestBytes d ++ front.extract 0 840,st) ∈ L)
    (seeded : Success L (Wire.seed .first) {pi := π,st,k := Front.packedSize} initial u)
    (drive : ∀ k : V.NS → OProg Bool, (k last).runLog L = some true →
      (V.driveN front [] Front.schedule (Front.startState u) k).runLog L = some true)
    (empty : last.buf.isEmpty = true) (anchor : Anchored L last.st)
    (run : e.Run L {u with st := last.st,pending := last.buf} goal initial eq) :
    At L v 213 last.st ∧ Anchored L e.v.st ∧ CursorAt L v π 214 6416 0 e.v := by
  have sf := schedule_fit
  have beginAt := at_header (v := v) uniq first (st := st) (by
    change (digestBytes d ++ v.extract 0 840,st) ∈ L
    rwa [h.header]) sf.header
  have q : Wire.seedQuery {pi := π,st,k := Front.packedSize} =
      digestBytes st ++ piece v (840,40) := by
    simp only [Wire.seedQuery,Front.packedSize,ByteArray.empty_append,ByteArray.extract_append_extract,
      Nat.min_eq_left (by decide : 6224 ≤ 6224+32),Nat.max_eq_right (by decide : 6224+32 ≤ 6224+40)]
    exact congrArg (digestBytes st ++ ·) (h.seed 6224 6264 (by decide) (by decide) (by decide)).symm
  obtain ⟨seed,fp,kp,bp⟩ := seed_route seeded _ _ q
  change u.k = 6360 at kp
  change u.pi = π at fp
  have frontRoute := front_route h bp drive
  have entered := frontRoute _ sf.front (seed _ sf.seed beginAt)
  rw [lengths.1] at entered
  change At L v 213 last.st at entered
  obtain ⟨_,content,_,hu⟩ := take_ok run.answers
  obtain ⟨_,mem,_,_,file,pos,buf⟩ := group_ok run.mix
  have noBuf : last.buf = .empty := by simpa [ByteArray.isEmpty] using empty
  have query : (digestBytes last.st ++ piece v (7392,56),e.v.st) ∈ L := by
    rw [hu,content] at mem
    simp only [noBuf,ByteArray.empty_append,kp,fp,ByteArray.extract_append_extract,
      Nat.min_eq_left (by decide : 6360 ≤ 6360+48),
      Nat.max_eq_right (by decide : 6360+48 ≤ 6360+48+8)] at mem
    rw [show piece v (7392,56) = π.extract 6360 6416 from
      on_disk h 6360 56 (by decide) (by decide)]
    exact mem
  refine ⟨entered,⟨_,anchor.extend _,query⟩,entered.step sf.mix query,?_,?_,by simp [buf]⟩
  · rw [file,hu]; exact fp
  · rw [pos,hu]; change u.k+48+8 = _; rw [kp]

structure HistoryAt (L : Log) (v π : Proof) (e : Execution) : Prop where
  first : CursorAt L v π 214 6416 0 e.v
  left : Milestones L v π 214 6416 0 e.a e.first
  middle : CursorAt L v π 267 12824 0 e.i
  right : Milestones L v π 267 12824 1 e.b e.middle
  last : CursorAt L v π 319 17440 0 e.j
  cs₀ : Captured L v 214 e.first.block.challenges
  cs₁ : Captured L v 267 e.middle.block.challenges
  cs₂ : Captured L v 319 e.last.challenges

theorem history {e : Execution} {goal : FE2} {initial : Digest × Array Packed674.Sample} {eq : Equation}
    (h : View π front v) (run : e.Run L c goal initial eq)
    (anchor : Anchored L e.v.st) (a : CursorAt L v π 214 6416 0 e.v) :
    HistoryAt L v π e := by
  have sf := schedule_fit
  obtain ⟨l₀,b₀,h₁,a₁⟩ := early_trace h run.first (by decide) (by decide) (by decide)
    anchor sf.first sf.left a
  change CursorAt L v π 267 12824 0 e.i at a₁
  obtain ⟨l₁,b₁,_,a₂⟩ := early_trace h run.middle (by decide) (by decide) (by decide)
    h₁ sf.middle sf.right a₁
  change CursorAt L v π 319 17440 0 e.j at a₂
  obtain ⟨_,_,_,fold,_⟩ := run.last.terminalLink
  exact ⟨a,b₀,a₁,b₁,a₂,l₀,l₁,(folds_trace h fold.run (by decide) (by decide) sf.last a₂).1⟩

end Packed674.Machine.Chain

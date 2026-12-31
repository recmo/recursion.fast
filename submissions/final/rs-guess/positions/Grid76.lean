import PrivateFlow
import OpeningTrace76Past
-- Adapted from PackedBundle0361, using the public header and the matching dispatch.
section ScopePackedBEEPGridFixed

namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS Lvm.Replay LeanVM.Parameters Lvm6 Lvm6.Balanced Lvm6.V
open Machine Machine.Future
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front
open scoped NNReal ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
noncomputable section

def Fixed76 (f : Dispatch) (test : List Ev → Nat → Test) (L t : Log)
    (gs : List Group) (h : List Ev) (s : NS) :=
  ∀ (more : Log) (q : ByteArray) (pre tail : Log),
    L = pre ++ tail → Trial.Entry.Opening.Trace.Route.History pre q (more.reverse ++ t) →
    (∃ b : ByteArray, (more.headD (q,default)).1 = digestBytes s.st ++ (s.buf ++ b)) →
    more.length < (gs.map width).sum → q.size % 8 = 0 →
    f pre q (more.reverse ++ t) = parse test gs h (32+s.buf.size) more q

variable {f : Dispatch} {test : List Ev → Nat → Test} {L t : Log} {gs : List Group}
    {h : List Ev} {s z : NS} {rs : List Nat} {n : Nat} {q bs : ByteArray}

theorem Fixed76.now (fixed : Fixed76 f test L t ((rs,n)::gs) h s)
    (eq : q = digestBytes s.st ++ (s.buf ++ bs))
    {pre tail : Log} (split : L = pre ++ tail) (hist : Trial.Entry.Opening.Trace.Route.History pre q t)
    (aligned : q.size % 8 = 0) :
    f pre q t = test (h ++ reads rs (bl bs)) n := by
  have get := fixed [] q pre tail split hist ⟨bs,eq⟩ (by simp [width]) aligned
  simpa only [List.reverse_nil,List.nil_append,parse,List.headD_nil,List.isEmpty_nil,
    ite_true,drop_prefix eq] using get

theorem Fixed76.later (fixed : Fixed76 f test L t ((rs,n)::gs) h s)
    (eq : q = digestBytes s.st ++ (s.buf ++ bs)) {x : Draw (n+1)} {xs : Log}
    (len : ((q,x 0)::xs).length = n+1)
    (val : ((q,x 0)::xs).map Prod.snd = List.ofFn x)
    (empty : z.buf = .empty) :
    Fixed76 f test L (((q,x 0)::xs).reverse ++ t) gs
      ((h ++ reads rs (bl bs)) ++ phaseSamples (chalOf ∘ x)) z := by
  intro more y pre tail split hist _ lt aligned
  let ys := (q,x 0)::xs
  have rev : (ys ++ more).reverse ++ t = more.reverse ++ (ys.reverse ++ t) := by
    rw [List.reverse_append,List.append_assoc]
  have bd : (ys ++ more).length < (List.map width ((rs,n)::gs)).sum := by
    rw [List.length_append,show ys.length = _ from len,List.map_cons,List.sum_cons,width]
    exact Nat.add_lt_add_left lt _
  have get := fixed (ys ++ more) y pre tail split (by rwa [rev]) ⟨bs,eq⟩ bd aligned
  rw [rev,parse,ite_eq_right (by simp [ys])] at get
  have take : (ys ++ more).take (n+1) = ys := by rw [← len]; exact List.take_left
  have drop : (ys ++ more).drop (n+1) = more := by rw [← len]; exact List.drop_left
  have ev : ys.map (fun p => Ev.sample (chalOf p.2)) = phaseSamples (chalOf ∘ x) := by
    rw [phaseSamples,Function.comp_def,List.ofFn_comp' x chalOf,← val,List.map_map,List.map_map]; rfl
  rw [take,drop,ev,show ((ys ++ more).headD (y,default)).1 = q from rfl,drop_prefix eq] at get
  rw [empty]; exact get

end
end Packed674.BEEP.Grid

end ScopePackedBEEPGridFixed

section ScopePackedBEEPGridSpell

namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS Lvm.Replay LeanVM.Parameters Lvm6 Lvm6.Balanced Lvm6.V
open Machine Machine.Future
open LeanVM.Protocol.Compile hiding Proof Bytes Word
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

variable {L t : Log} {raw : ByteArray} {s z : NS} {n : Nat}

def Prior76 (L : Log) (d : Digest) (t : Log) :=
  ∀ buf : ByteArray, (digestBytes d ++ buf).size ≤ queryCap → Trial.Entry.Opening.Trace.Route.History L (digestBytes d ++ buf) t

theorem Trace.spell76 (h : Trace L raw s z (List.replicate (n+1) 0)) (pre : Prior76 L s.st t) :
    ∃ (x : Draw (n+1)) (tail : Log),
      let xs := (query s,x 0)::tail
      Trial.Entry.Opening.Trace.Route.History L (query s) t ∧ Recorded L (query s) x ∧ xs.length = n+1 ∧
      xs.map Prod.snd = List.ofFn x ∧
      evs raw z = evs raw s ++ phaseSamples (chalOf ∘ x) ∧
      z.buf = .empty ∧ Prior76 L z.st (xs.reverse ++ t) := by
  induction n generalizing s t with
  | zero =>
    rw [List.replicate_succ] at h
    cases h with
    | rd nz => exact (nz rfl).elim
    | @draw a b d ws cap mem next =>
      cases next
      have hist := pre _ cap
      refine ⟨fun _ => d,[],hist,⟨mem,trivial⟩,rfl,?_,?_,rfl,fun _ e => .next hist mem e⟩
      · simp [List.ofFn_succ]
      · simp [evs,pushDraw,phaseEvent,phaseSamples,List.ofFn_succ]
  | succ n ih =>
    rw [List.replicate_succ] at h
    cases h with
    | rd nz => exact (nz rfl).elim
    | @draw a b d ws cap mem next =>
      have hist := pre _ cap
      have before : Prior76 L d ((query s,d)::t) := fun _ e => .next hist mem e
      obtain ⟨y,tail,_,seen,len,vals,eq,empty,prior⟩ := ih next before
      let x : Draw (n+2) := Fin.cons d y
      let ys : Log := (query (pushDraw s d),y 0)::tail
      have h0 : x 0 = d := rfl
      have hy : Fin.tail x = y := by funext i; simp [x,Fin.tail]
      have hq : query (pushDraw s d) = digestBytes d := ByteArray.append_empty
      refine ⟨x,ys,hist,?_,?_,?_,?_,empty,?_⟩
      · rw [Recorded,h0,hy,← hq]; exact ⟨mem,seen⟩
      · exact congrArg Nat.succ len
      · rw [List.map_cons,show ys.map Prod.snd = _ from vals,List.ofFn_succ]
        simp [x]
      · rw [eq]
        simp [evs,pushDraw,phaseEvent,phaseSamples,List.ofFn_succ,x,List.append_assoc]
      · rw [List.reverse_cons,List.append_assoc,h0]
        exact prior

end Packed674.BEEP.Grid

end ScopePackedBEEPGridSpell
section ScopePackedBEEPGridSafe

namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS Lvm.Replay LeanVM.Parameters Lvm6 Lvm6.Balanced Lvm6.V Finset
open Machine Machine.Future
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front
open scoped NNReal ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
noncomputable section

variable {α : Type} {P : VerifierProgram α} {pre : List Ev → Prop}
    {post : α → List Ev → Prop} (S : Spec P pre post Params17BS.εIB_enn 0 0)
    {f : Dispatch} {L t : Log} {gs : List Group}
    {h : List Ev} {s z : NS} {rs ws : List Nat} {n : Nat} {q bs raw : ByteArray}

theorem protected_draw76 (clean : ¬FullBad L) (live : (book (Machine.schedule (Trial.Entry.Opening.Trace.Route.dispatch f)) L).failed = false)
    (fixed : Fixed76 f (sampleTest S) L t ((rs,n)::gs) h s)
    (aligned : q.size % 8 = 0)
    (eq : q = digestBytes s.st ++ (s.buf ++ bs)) (hist : Trial.Entry.Opening.Trace.Route.History L q t)
    {x : Draw (n+1)} (seen : Recorded L q x)
    (hr : P.Reach initial (h ++ reads rs (bl bs)))
    (low : S.V initial (h ++ reads rs (bl bs)) ≤ Params17BS.εIB_enn)
    (valid : P.after ((h ++ reads rs (bl bs)) ++ phaseSamples (chalOf ∘ x)) ≠ none) :
    S.V initial ((h ++ reads rs (bl bs)) ++ phaseSamples (chalOf ∘ x)) ≠ 1 := by
  have a := seen
  rw [Recorded] at a
  obtain ⟨beg,tail,split⟩ := List.append_of_mem a.1
  rw [show (q,x 0)::tail = [(q,x 0)] ++ tail from rfl,← List.append_assoc] at split
  obtain ⟨ne,issue⟩ := hist.issued clean f split
  rw [fixed.now eq (split.trans (List.append_assoc ..)) (hist.prefix clean split) aligned] at issue
  rw [split] at live clean seen
  have miss := vector_escape (window S (h ++ reads rs (bl bs)) n) ne clean live (congrArg Test.run issue) seen
  intro one
  rw [window,ite_eq_left (And.intro hr low)] at miss
  exact miss (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,valid,one⟩⟩)

end
end Packed674.BEEP.Grid

end ScopePackedBEEPGridSafe

section ScopePackedBEEPGridFlow

namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS Lvm.Replay LeanVM.Parameters Lvm6 Lvm6.Balanced Lvm6.V Finset
open Machine Machine.Future
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front
open scoped NNReal ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
noncomputable section

variable {α : Type} {P : VerifierProgram α} {pre : List Ev → Prop}
    {post : α → List Ev → Prop} (S : Spec P pre post Params17BS.εIB_enn 0 0)
    {f : Dispatch} {L t : Log} {gs : List Group}
    {h : List Ev} {s z : NS} {rs ws : List Nat} {n : Nat} {q bs raw : ByteArray}

theorem flow76 (clean : ¬FullBad L) (live : (book (Machine.schedule (Trial.Entry.Opening.Trace.Route.dispatch f)) L).failed = false)
    (tr : Trace L raw s z (gs.flatMap code)) (well : gs.all (fun g => !g.1.isEmpty && g.1.all (· != 0)))
    (aligned : gs.all (fun g => decide (g.1.sum % 8 = 0))) (pending : s.buf.size % 8 = 0)
    (fixed : Fixed76 f (sampleTest S) L t gs (evs raw s) s)
    (prior : Prior76 L s.st t) (reach : P.Reach initial (evs raw s))
    (safe : S.V initial (evs raw s) ≠ 1) (valid : P.after (evs raw z) ≠ none) :
    S.V initial (evs raw z) ≠ 1 := by
  induction gs generalizing s t with
  | nil =>
    rw [List.flatMap_nil] at tr
    cases tr
    exact safe
  | cons g gs ih =>
    obtain ⟨rs,n⟩ := g
    simp only [List.all_cons,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff] at well
    rw [List.flatMap_cons,code,List.append_assoc] at tr
    obtain ⟨a,readsTr,cont⟩ := tr.split
    obtain ⟨b,drawsTr,rest⟩ := cont.split
    obtain ⟨bs,st,buf,eq⟩ := readsTr.chunks well.1.2
    have qa : query a = digestBytes s.st ++ (s.buf ++ bs) := by rw [query,st,buf]
    obtain ⟨x,tail,hist,seen,len,val,ev,empty,past⟩ := drawsTr.spell76 (st.symm ▸ prior)
    obtain ⟨suffix,finish⟩ := rest.evs_prefix
    rw [finish] at valid
    have defB := phase_defined valid
    rw [ev,eq] at defB
    obtain ⟨hr,small⟩ := read_bound S reach safe well.1.1 (phase_defined defB)
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at aligned
    have size : (query a).size % 8 = 0 := by
      rw [query,ByteArray.size_append,show (digestBytes a.st).size = 32 from a.st.size_toArray,
        readsTr.sum_read well.1.2]
      have ha : rs.sum % 8 = 0 := aligned.1
      have zero : (32+(s.buf.size + rs.sum)) % 8 = 0 := by
        rw [Nat.add_mod, Nat.add_mod s.buf.size, pending, ha]
      exact zero
    have safeB := protected_draw76 S clean live fixed size qa hist seen hr small defB
    refine ih rest well.2 aligned.2 (by rw [empty]; decide) ?_ past ?_ ?_
    · rw [ev,eq]
      exact fixed.later qa len val empty
    · rw [ev,eq]
      exact samples_reachable _ (List.ofFn (chalOf ∘ x)) hr defB
    · rwa [ev,eq]

end
end Packed674.BEEP.Grid

end ScopePackedBEEPGridFlow

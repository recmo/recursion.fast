import PackedBEEPGridLayout
import PackedBEEPGridChunks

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

def Fixed (f : Dispatch) (test : List Ev → Nat → Test) (L t : Log)
    (gs : List Group) (h : List Ev) (s : NS) :=
  ∀ (more : Log) (q : ByteArray) (pre tail : Log),
    L = pre ++ tail → History pre q (more.reverse ++ t) →
    (∃ b : ByteArray, (more.headD (q,default)).1 = digestBytes s.st ++ (s.buf ++ b)) →
    more.length < (gs.map width).sum →
    f pre q (more.reverse ++ t) = parse test gs h (32+s.buf.size) more q

variable {f : Dispatch} {test : List Ev → Nat → Test} {L t : Log} {gs : List Group}
    {h : List Ev} {s z : NS} {rs : List Nat} {n : Nat} {q bs : ByteArray}

theorem drop_prefix (eq : q = digestBytes s.st ++ (s.buf ++ bs)) :
    (bl q).drop (32+s.buf.size) = bl bs := by
  have len : (digestBytes s.st).size = 32 := s.st.size_toArray
  rw [eq,← ByteArray.append_assoc,bl_append,← List.drop_left
    (l₁ := bl (digestBytes s.st ++ s.buf)) (l₂ := bl bs)]
  simp [bl_size,ByteArray.size_append,len]

theorem Fixed.now (fixed : Fixed f test L t ((rs,n)::gs) h s)
    (eq : q = digestBytes s.st ++ (s.buf ++ bs))
    {pre tail : Log} (split : L = pre ++ tail) (hist : History pre q t) :
    f pre q t = test (h ++ reads rs (bl bs)) n := by
  have get := fixed [] q pre tail split hist ⟨bs,eq⟩ (by simp [width])
  simpa only [List.reverse_nil,List.nil_append,parse,List.headD_nil,List.isEmpty_nil,
    ite_true,drop_prefix eq] using get

theorem Fixed.later (fixed : Fixed f test L t ((rs,n)::gs) h s)
    (eq : q = digestBytes s.st ++ (s.buf ++ bs)) {x : Draw (n+1)} {xs : Log}
    (len : ((q,x 0)::xs).length = n+1)
    (val : ((q,x 0)::xs).map Prod.snd = List.ofFn x)
    (empty : z.buf = .empty) :
    Fixed f test L (((q,x 0)::xs).reverse ++ t) gs
      ((h ++ reads rs (bl bs)) ++ phaseSamples (chalOf ∘ x)) z := by
  intro more y pre tail split hist _ lt
  let ys := (q,x 0)::xs
  have rev : (ys ++ more).reverse ++ t = more.reverse ++ (ys.reverse ++ t) := by
    rw [List.reverse_append,List.append_assoc]
  have bd : (ys ++ more).length < (List.map width ((rs,n)::gs)).sum := by
    rw [List.length_append,show ys.length = _ from len,List.map_cons,List.sum_cons,width]
    exact Nat.add_lt_add_left lt _
  have get := fixed (ys ++ more) y pre tail split (by rwa [rev]) ⟨bs,eq⟩ bd
  rw [rev,parse,ite_eq_right (by simp [ys])] at get
  have take : (ys ++ more).take (n+1) = ys := by rw [← len]; exact List.take_left
  have drop : (ys ++ more).drop (n+1) = more := by rw [← len]; exact List.drop_left
  have ev : ys.map (fun p => Ev.sample (chalOf p.2)) = phaseSamples (chalOf ∘ x) := by
    rw [phaseSamples,Function.comp_def,List.ofFn_comp' x chalOf,← val,List.map_map,List.map_map]; rfl
  rw [take,drop,ev,show ((ys ++ more).headD (y,default)).1 = q from rfl,drop_prefix eq] at get
  rw [empty]; exact get

end
end Packed674.BEEP.Grid

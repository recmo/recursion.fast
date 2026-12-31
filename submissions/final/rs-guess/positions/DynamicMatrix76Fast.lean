import DynamicMatrix76

namespace Trial.Entry.DynamicMatrix
open Lvm Lvm.E2V Lvm.Typed Lvm6 Lvm6.V Lvm6.Ty Lvm6.Subfield32.Fast
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

-- The alpha-independent plan uses 7 x bits and 6 y bits per low pattern.
-- The two remaining coordinates use 13 and 15 bits respectively.
def table (p : List FE2) (j : Nat) :=
  let c := chunk p
  c.weights.getD (j%c.radix) 0

def low (p : List FE2) := p.take 7 ++ (p.drop 20).take 6

def highX (p : List FE2) := (p.take 20).drop 7

def highY (p : List FE2) := (p.drop 20).drop 6

theorem point (p : List FE2) (hp : p.length = 41) (h : Group) (t : Tap) :
    eqAtF p ((combine h t).x + 2^xVars*(combine h t).y) =
      table (highX p) h.x * table (highY p) h.y * table (low p) t.1 := by
  let r := (combine h t).x + 2^xVars*(combine h t).y
  have e : r = t.1%128 + 128*(h.x%8192) + 1048576*(t.1/128%64 + 64*h.y) := rfl
  have len : (p.take 20).length = 20 := by simp [hp]
  have la : (p.take 7).length = 7 := by simp [hp]
  have lb : (highX p).length = 13 := by simp [highX,hp]
  have lc : ((p.drop 20).take 6).length = 6 := by simp [hp]
  have split := eqAtF_append (p.take 20) (p.drop 20) r
  rw [List.take_append_drop,len] at split
  have x := eqAtF_append ((p.take 20).take 7) (highX p) r
  rw [highX,List.take_append_drop,List.take_take,show min 7 20 = 7 by decide,la] at x
  have y := eqAtF_append ((p.drop 20).take 6) (highY p) (r/2^20)
  rw [highY,List.take_append_drop,lc] at y
  have mod_eq (q : List FE2) (i j : Nat) (he : i%2^q.length = j%2^q.length) :
      eqAtF q i = eqAtF q j := by rw [eqAtF_mod q i,he,← eqAtF_mod]
  have a := mod_eq (p.take 7) r t.1 (by rw [la]; omega)
  have b := mod_eq (highX p) (r/2^7) h.x (by rw [lb]; omega)
  have c := mod_eq ((p.drop 20).take 6) (r/2^20) (t.1/2^7) (by rw [lc]; omega)
  have d : r/2^20/2^6 = h.y := by omega
  change eqAtF p r = _
  rw [split,x,y,a,show eqAtF ((p.take 20).drop 7) (r/2^7) = _ from b,c,d]
  simp only [table,chunk_ok,low,eqAtF_append,la,highY,highX]
  ac_rfl

def selector (g : FE2) (o : Nat) := if o = 0 then 1 else if o = 1 then g else g*g

def pattern (a : Chunk) (ts : Array Tap) : FE2 :=
  ts.toList.foldl (fun s t =>
    let k := a.weights.getD (t.1%a.radix) 0
    s + if t.2 == 1 then k else m2B t.2 k) 0

def multiplier (x y : Chunk) (g : FE2) (h : Group) : FE2 :=
  m2B (selector g h.o)
    (m2B (x.weights.getD (h.x%x.radix) 0) (y.weights.getD (h.y%y.radix) 0))

def staticFast (t : Template) (g : FE2) (p : List FE2) :=
  if p.length = 41 then
    let a := chunk (low p)
    let x := chunk (highX p)
    let y := chunk (highY p)
    let ps := t.patterns.map (pattern a)
    t.groups.toList.foldl (fun sum h =>
      sum + m2B (multiplier x y g h) (ps.getD h.pat 0)) 0
  else changeEval (constantRows t) g p

def evaluate (t : Template) : Capture.Matrix := fun a b g p =>
  staticFast t g p + changeEval (variableRows t a b) g p

theorem pattern_eq (p : List FE2) (ts : Array Tap) :
    pattern (chunk (low p)) ts =
      (ts.toList.map fun t => t.2 * table (low p) t.1).sum := by
  unfold pattern
  generalize ts.toList = xs
  suffices ∀ s : FE2, xs.foldl (fun s t =>
      let k := (chunk (low p)).weights.getD (t.1%(chunk (low p)).radix) 0
      s + if t.2 == 1 then k else m2B t.2 k) s =
        s + (xs.map fun t => t.2 * table (low p) t.1).sum by simpa using this 0
  induction xs with
  | nil => simp
  | cons t xs ih =>
    intro s
    rw [List.foldl_cons,ih,List.map_cons,List.sum_cons,add_assoc]
    by_cases q : t.2 = 1 <;> simp [q,table,m2B_mul]

theorem group_eq (p : List FE2) (hp : p.length = 41) (g : FE2) (h : Group)
    (ts : Array Tap) :
    m2B (multiplier (chunk (highX p)) (chunk (highY p)) g h)
      (pattern (chunk (low p)) ts) = Grid.Compact.coefficient (ts.toList.map (combine h)) g p := by
  rw [pattern_eq,m2B_mul]
  have hw : multiplier (chunk (highX p)) (chunk (highY p)) g h =
      selector g h.o * (table (highX p) h.x * table (highY p) h.y) := by
    simp only [multiplier,table,m2B_mul]
  rw [hw]
  generalize ts.toList = xs
  induction xs with
  | nil => simp [Grid.Compact.coefficient]
  | cons t xs ih =>
    rw [List.map_cons,List.sum_cons,mul_add,ih,List.map_cons]
    unfold Grid.Compact.coefficient
    rw [List.foldr_cons,point p hp h t]
    apply congrArg (· + _)
    change _ = selector g h.o * (t.2 * _)
    ac_rfl

theorem append (es fs : List EntT) (g : FE2) (p : List FE2) :
    Grid.Compact.coefficient (es++fs) g p =
      Grid.Compact.coefficient es g p + Grid.Compact.coefficient fs g p := by
  induction es with
  | nil => simp [Grid.Compact.coefficient]
  | cons e es ih =>
    simp only [Grid.Compact.coefficient,List.cons_append,List.foldr_cons] at ih ⊢
    rw [ih,add_assoc]

theorem static_eq (t : Template) (g : FE2) (p : List FE2) :
    staticFast t g p = Grid.Compact.coefficient (constantRows t) g p := by
  unfold staticFast constantRows
  split
  · rename_i hp
    have lookup (i : Nat) : (t.patterns.map (pattern (chunk (low p)))).getD i 0 =
        pattern (chunk (low p)) (t.patterns.getD i #[]) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_map,Array.getD_eq_getD_getElem?]
      cases t.patterns[i]? <;> rfl
    simp only [lookup,group_eq p hp]
    generalize t.groups.toList = hs
    suffices ∀ s : FE2, hs.foldl (fun sum h =>
      sum + Grid.Compact.coefficient ((t.patterns.getD h.pat #[]).toList.map (combine h)) g p) s =
      s + Grid.Compact.coefficient (hs.flatMap fun h =>
        (t.patterns.getD h.pat #[]).toList.map (combine h)) g p by simpa using this 0
    induction hs with
    | nil => simp [Grid.Compact.coefficient]
    | cons h hs ih =>
      intro s
      rw [List.foldl_cons,ih,List.flatMap_cons,append,add_assoc]
  · exact changeEval_eq _ _ _

theorem evaluate_ok (t : Template) (a b : Array Nat) :
    Grid.Compact.CoefficientOk (entries76 t a b) (evaluate t a b) := by
  intro g x y
  rw [evaluate,static_eq,changeEval_eq,← append]
  exact Grid.Compact.coefficient_ok _ _ _ _

end Trial.Entry.DynamicMatrix

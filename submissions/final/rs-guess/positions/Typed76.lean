import FastProject76

namespace Trial.Entry.Capture
open LeanVM.Parameters Lvm6.Ring Lvm6.Balanced
open Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast
open Packed674 Packed674.Unified.Terminal.Grid Tables Packed674.Columns14.Internal
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

-- Each span names source words in the typed sumcheck and their physical
-- destinations in the committed stack. The odd terminal pair is committed
-- in full, including its second word.
structure Span where
  src : Nat
  dst : Nat
  count : Nat
  deriving Inhabited

def xsBase := publicStart + 1024
def ysBase := xsBase + 17 * 512
def mdBase := ysBase + 4 * 512

def spans : List Span :=
  [⟨0,393216,154602⟩,⟨1048576,950272,34643⟩,⟨1114112,950272+34643,597⟩] ++
  (List.range 17).map (fun i => ⟨xsBase + 512*i + 60,1015808 + 512*i + 60,449⟩) ++
  (List.range 4).flatMap (fun i =>
    [⟨ysBase + 512*i + 60,cell i 2038,449⟩,⟨mdBase+i,cell i 2037,1⟩])

def source (p : List FE2) : Built (Nat → FE2) :=
  let cache := Bridge.pairTables (p.take 10) (p.drop 10)
  let lo := (cache.getD 0 ⟨fun _ => 0⟩).read
  let hi := (cache.getD 1 ⟨fun _ => 0⟩).read
  let scale := 2^(p.take 10).length
  ⟨fun i => m2B (lo i) (hi (i/scale))⟩

theorem source_eq (p : List FE2) : (source p).read = eqAtFB p := by
  funext i
  simp only [source,Bridge.pair_lo,Bridge.pair_hi,m2B_mul,eqAtFB_eq,← eqAtF_append,List.take_append_drop]

def wordTerms (n : Nat) (x : FE2) : List Bridge.Term :=
  let y := m2B invOnePlusGFE2 x
  [(2*n,y),(2*n+1,x+y)]

def termsAt (f : Nat → FE2) (s : Span) :=
  (List.range s.count).flatMap fun j => wordTerms (s.dst+j) (f (s.src+j))

def typedTerms (p : List FE2) :=
  let f := (source p).read
  spans.flatMap (termsAt f)

def typed : Project := fun r eq =>
  Bridge.fastProject eq (typedTerms r.core.wire.ry)

theorem typed_eq (r : Result) (eq : Equation) :
    typed r eq = Bridge.project eq (spans.flatMap (termsAt (eqAtFB r.core.wire.ry))) := by
  rw [typed,Bridge.fastProject_eq,typedTerms,source_eq]

-- The subfield embedding of one word, evaluated on the extracted limbs.
noncomputable def decodedWord (z : Idx → E2) (n : Nat) :=
  invOnePlusG * ofK2 (Bridge.unpack z (2*n)) +
    (1+invOnePlusG) * ofK2 (Bridge.unpack z (2*n+1))

noncomputable def spanValue (z : Idx → E2) (p : List FE2) (s : Span) :=
  ((List.range s.count).map fun j =>
    (eqAtFB p (s.src+j)).toE2 * decodedWord z (s.dst+j)).sum

theorem word_eq (z : Idx → E2) (n : Nat) (x : FE2) :
    ((wordTerms n x).map fun t => t.2.toE2 * ofK2 (Bridge.unpack z t.1)).sum =
      x.toE2 * decodedWord z n := by
  simp only [wordTerms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    decodedWord,m2B_mul,FE2.fe2_mul_eq,FE2.toE2_add,toE2_invOnePlusGFE2]
  ring

theorem stack_typed (z : Idx → E2) (p : List FE2) :
    BEEP.stackValue z (Bridge.placed (typedTerms p)) =
      (spans.map (spanValue z p)).sum := by
  have distribute (ss : List Span) :
      ((ss.flatMap (termsAt (eqAtFB p))).map fun t =>
        t.2.toE2 * ofK2 (Bridge.unpack z t.1)).sum = (ss.map (spanValue z p)).sum := by
    induction ss with
    | nil => simp
    | cons s ss ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]
      unfold termsAt spanValue
      induction List.range s.count with
      | nil => simp
      | cons j js step =>
        rw [List.flatMap_cons,List.map_append,List.sum_append,word_eq,List.map_cons,List.sum_cons]
        rw [add_assoc,step,← add_assoc]
  rw [Bridge.stack_eq,typedTerms,source_eq]
  exact distribute spans

theorem omitted_typed (i : Nat)
    (h : (154602 ≤ i ∧ i < 17*16384) ∨ (48*16384 ≤ i ∧ i < 53*16384)) :
    Bridge.route ((if i < 17*16384 then 393216+i else i-7*16384)/2) = none := by
  unfold Bridge.route Bridge.rank
  split_ifs <;> first | omega | rfl

end Trial.Entry.Capture

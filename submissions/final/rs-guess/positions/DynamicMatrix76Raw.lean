import DynamicMatrix76Index

namespace Trial.Entry.DynamicMatrix.Symbolic
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters Packed674.Shared
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

-- Preserve the raw instruction order. Each record describes either a fixed
-- row entry or a single variable word of that entry.
inductive Raw where
  | constant : EntT → Raw
  | variableWord : Patch → Raw

def Raw.base : Raw → EntT
  | .constant e => e
  | .variableWord p => p.base

def Raw.symbol : Raw → Term
  | .constant e => fixed e
  | .variableWord p => atom p

def Raw.apply (v : Values) : Raw → EntT
  | .constant e => e
  | .variableWord p => unpackEntry (patchWord v p)

def Raw.good : Raw → Bool
  | .constant e => decide (e.x < 524288)
  | .variableWord p => validPatch p && plain p

theorem Raw.sound (v : Values) (r : Raw) (ok : r.good = true) :
    (r.apply v).x = r.base.x ∧ (r.apply v).o = r.base.o ∧
    den v r.symbol = ((r.apply v).y,cE (r.apply v)) ∧ (r.apply v).x < 524288 := by
  cases r with
  | constant e =>
    exact ⟨rfl,rfl,fixed_den v e,of_decide_eq_true ok⟩
  | variableWord p =>
    simp only [good,Bool.and_eq_true] at ok
    obtain ⟨x,o,d⟩ := patch_den v p ok.1 ok.2
    exact ⟨x,o,d,x.symm ▸ (by have q := ok.1; simp [validPatch] at q; exact q.1.1.1.2)⟩

def raw (es : List Raw) := indexed 524288 es Raw.base Raw.symbol

theorem raw_ok (v : Values) (es : List Raw) (ok : es.all Raw.good = true) :
    rows v (bounded 524288 (raw es)) = formRows (es.map (Raw.apply v)) := by
  funext i k
  by_cases h : i < 524288
  · simp only [rows,bounded,h,ite_true,raw,indexed_ok _ _ _ _ i h]
    apply select_ok
    intro e he
    obtain ⟨x,o,d,_⟩ := Raw.sound v e (List.all_eq_true.mp ok e he)
    exact ⟨x,o,d⟩
  · have empty : ((es.map (Raw.apply v)).filter fun e =>
        decide (inOE k.val e.o ∧ e.x = i)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro e he
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
      have := (Raw.sound v r (List.all_eq_true.mp ok r hr)).2.2.2
      simp only [decide_eq_true_eq]
      omega
    simp only [rows,bounded,ite_eq_right h,formRows,empty,lower,List.map_nil]

end Trial.Entry.DynamicMatrix.Symbolic

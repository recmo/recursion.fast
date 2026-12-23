import TerminalTyped

namespace Packed674.Unified.Terminal.Matrix
open Lvm Lvm.Loop Lvm.Typed Lvm6 Lvm6.V
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- All auxiliary word vectors receive disjoint 64-word slots. The
    projection into the subfield stack can then share one bit-plane view. -/
def solve (q : Program) (s : LSpec) : Except String LayI.LayI :=
  LayI.mkLayI q s [] (s.auxWords.map fun n => if n == 0 then none else some 0) 19

/-- Group the matrix by its two selector bits and the upper nine row bits.
    The input is untrusted. The table check below recomputes all entries. -/
def gather (entries : Array (FE2 × Nat)) : GK := Id.run do
  let mut buckets : Array (Array (Nat × Nat × Nat × Nat × FE2)) := Array.replicate 2048 #[]
  for (c,k) in entries do
    let x := (k >>> 2) % (2^20)
    let o := k % 4
    let i := x >>> 11
    buckets := buckets.modify (4*i+o) fun bucket =>
      bucket.push (2048*i, o, x % 2048, k >>> 22, c)
  return mkGKL 11 buckets.flatten

structure Cache where
  plain : PT
  plan : GK2L
  even : GK
  evenPlan : GK2L
  odd : GK
  keys : PTKs

def build (entries : Array (FE2 × Nat)) : Cache :=
  let g := gather entries
  let blank := mkGKL 11 #[]
  let base := PT.ofClsF #[] #[] 0
  ⟨{base with gk := #[g]}, buildGK2L g, blank, buildGK2L blank, blank, PT.ksOf base⟩

def Cache.table (m : Cache) := pairedTable m.plain m.even m.odd

def Cache.checked (m : Cache) (q : Program) (lay : Lay) :=
  phiChkG q lay m.table && twinOK false m.even && twinOK true m.odd &&
  m.plain.okB && m.plain.gk.size == 1 && (m.plain.gk.getD 0 default).l == 11 &&
  gk2lOk (m.plain.gk.getD 0 default) m.plan && gk2lOk m.even m.evenPlan

/-- One complete 43-coordinate matrix evaluation. Cache validation is a
    static premise of the verifier, not work repeated for each point. -/
def Cache.eval (m : Cache) (pt : List FE2) : FE2 :=
  if pt.length = 43 then
    evalPaired2LSharedWithKs {m.plain with gk := #[]} (m.plain.gk.getD 0 default) m.plan
      m.even m.evenPlan m.odd [] m.keys pt
  else m.table.eval8 pt

theorem Cache.correct {m : Cache} {q : Program} {lay : Lay} (valid : lay.Ok q)
    (ok : m.checked q lay = true) : PhiOk m.eval q lay := by
  simp only [checked, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨check,he⟩,ho⟩,hp⟩,hs⟩,hl⟩,hg⟩,ht⟩ := ok
  rw [phiChkG_eq] at check
  have eq : m.eval = m.table.eval := by
    funext pt
    unfold eval
    split
    · rename_i len
      rw [evalPaired2LSharedWithKs_eq m.plain m.plan m.even m.evenPlan m.odd [] m.keys pt
        len hp hs hl hg he ht ho (by simp), evalPaired_eq _ _ _ he ho]
      simp [table]
    · exact PT.eval8_eq _ _
  rw [eq]
  exact phiChk_ok valid check

end Packed674.Unified.Terminal.Matrix

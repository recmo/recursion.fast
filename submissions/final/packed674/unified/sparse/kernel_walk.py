"""Reuse the plan walker for both concrete simulator projections.

Stage after node_parts.py. The kernel still checks the schedule predicates.
The emitted list equalities follow by induction on an arbitrary schedule,
without computing and comparing two copies of each full plan.
"""
from pathlib import Path
import sys


WALK = """open private walkPlanOnly4 WS4.mk in planOnly4

private theorem walkOnly_eq (L : List Lev4) (s : List Item4) (w : WS4Sim) :
    walkPlanOnly4 L (WS4.mk w.i w.st w.buf w.caps w.pd0) s = (walkPlan4Sim L w s).1 := by
  induction s generalizing w with
  | nil => rfl
  | cons it s ih =>
    rw [walkPlan4Sim]
    have h := ih (stepPlan4 L w it).2
    cases it with
    | D n => cases n <;> (simp only [walkPlanOnly4, stepPlan4] at h ⊢; rw [h] <;> rfl)
    | _ => simp only [walkPlanOnly4, stepPlan4] at h ⊢; rw [h] <;> rfl

private theorem planOnly_eq (L : List Lev4) (h : Nat) (s : List Item4) :
    (planOnly4 L h s).drop 2 = (walkPlan4Sim L ⟨2,1,0,[],0⟩ s).1 :=
  walkOnly_eq L s ⟨2,1,0,[],0⟩

"""


def stage(root):
    path = root / "lean/InnerNodePlan.lean"
    source = path.read_text()
    start = source.index("/-- **Kernel-verified static plan/schedule alignment")
    statement = source.index("theorem plans4_sched_static :", start)
    body = source.index(" := by\n", statement) + len(" := by\n")
    proof = "  decide +kernel\n"
    if not source.startswith(proof, body):
        raise ValueError("review the changed schedule proof")
    result = ("import Batteries.Tactic.OpenPrivate\n" + source[:start] + WALK
              + source[statement:body]
              + "  refine ⟨planOnly_eq _ _ _, ?_, planOnly_eq _ _ _, ?_⟩ <;> decide +kernel\n"
              + source[body+len(proof):])
    path.write_text(result)


if __name__ == "__main__":
    stage(Path(sys.argv[1]))

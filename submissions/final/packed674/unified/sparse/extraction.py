"""Install the physical sparse claim, logical replay and inverse machine reads."""

from grid_stage import _between, _replace

GRID = "Packed674.Unified.Terminal.Grid."
SPARSE = "Packed674.Machine.Sparse."


def rewrite(name, text):
    if name == "PackedBundle0308":
        text = "import SparseFront\n" + text
        return _replace(text, GRID+"observedDirect", GRID+"sparseDirect")
    if name in {"PackedBundle0338", "PackedBundle0353"}:
        text = _replace(text, GRID+"observedDirect_eq", GRID+"sparseDirect_eq")
        text = _replace(text, GRID+"observed", GRID+"sparseObserved")
        if name == "PackedBundle0353":
            text = _replace(text, GRID+"retained", GRID+"sparseRetained", 2)
            text = _replace(text, GRID+"Captured.outputs_eq", GRID+"Captured.sparseOut_eq")
            text = _replace(text, "⟨a.claim x,rfl,rfl,a.dot_ok x,a.mle x⟩",
                            f"⟨{GRID}physical (a.claim x),rfl,rfl,a.sparse_agrees x,{GRID}physical_mle _ (a.mle x)⟩")
        return text
    if name == "PackedNodeReplay":
        return _between(text, "    replayP (frontProgram x)", "  rw [fast] at rel", f"""    ∃ c : FClaim, cl = {GRID}physical c ∧
      replayP (frontProgram x) (tr.map (NV.val raw)) = some (c.dec,[]) := by
  have checked : Packed674.Unified.Terminal.liveOk = true := by
    unfold frontWitness {GRID}sparseRetained at ok
    exact Packed674.Front.live_guard ok
  obtain ⟨c,eq,fast⟩ := {GRID}retained_original checked ok
  refine ⟨c,eq,?_⟩
  change frontFast x raw tr = some (c,[]) at fast
  have rel := tw_front x flag checked raw tr
""")
    if name == "PackedBundle0356":
        text = "import SparseHolds\n" + text
        text = _replace(text, "    replayP (BEEP.frontProgram (hdrView P17B (hdrBytesB a.front)))\n",
                        f"    ∃ c : FClaim, a.cl = {GRID}physical c ∧\n      replayP (BEEP.frontProgram (hdrView P17B (hdrBytesB a.front)))\n")
        text = _replace(text, " = some (a.cl.dec,[]) :=\n  BEEP.frontWitness_replay",
                        " = some (c.dec,[]) :=\n  BEEP.frontWitness_replay")
        text = _replace(text, """      StackClaim6.Holds 21 out q :=
  ⟨a.cl.dec, h.front_replay flag, cube_holds holds⟩""",
                        f"""      StackClaim6.Holds 21 out ({SPARSE}logical q) := by
  obtain ⟨c,eq,rep⟩ := h.front_replay flag
  rw [eq] at holds
  exact ⟨c.dec, rep, ({SPARSE}logical_holds c q).mp (cube_holds holds)⟩""")
        return _replace(text,"choose (header t) (selected u pre t q)",
                        f"choose (header t) ({SPARSE}logical (selected u pre t q))")
    if name == "PackedBundle0362":
        text = _replace(text, "(hs : s = stackOf (stackPacked ((roots.inputs u).message 0 a.exec.first.block)))",
                        f"(hs : s = {SPARSE}logical (stackOf (stackPacked ((roots.inputs u).message 0 a.exec.first.block))))")
        text = _replace(text,"have low : IsLowB s := fun j _ => stackOf_low _ j",
                        f"have low : IsLowB ({SPARSE}logical s) := fun j _ => {SPARSE}logical_low _ j")
        for var in ("roots","e"):
            stack = f"(stackOf (stackPacked (({var}.inputs u).message 0 a.exec.first.block)))"
            text = _replace(text,"liveLay (hdrView P17B (hdrBytesB a.front))\n      "+stack,
                            f"liveLay (hdrView P17B (hdrBytesB a.front))\n      ({SPARSE}logical {stack})")
        return text
    if name in {"UnifiedFinish","UnifiedFinishSem"}:
        text = text.replace("install","Sparse.install")
        if name == "UnifiedFinish":
            text = "import SparseInstall\n" + text
            return _between(text, "/-- The development harness", "theorem terminal_size",
                            "def terminalWords : Nat := 455671\n\n")
        text = _replace(text,"(children : Packed674.Machine.Children T q)",
                        "(children : q = Sparse.logical (stackOf (stackPacked T)))")
        text = _replace(text, "  let a := semXIR I (normalization 0) s", "  subst q\n  let a := semXIR I (normalization 0) s")
        return _between(text,"  have childData :", "  have room :",
                        "  obtain ⟨hb,heap⟩ := Sparse.install_sem T I a ha size data\n")
    if name == "UnifiedOuter":
        text = _replace(text, "  stackOf (stackPacked ((e.inputs u).message 0 a.exec.first.block))",
                        "  Sparse.logical (stackOf (stackPacked ((e.inputs u).message 0 a.exec.first.block)))")
        return _replace(text,"(children_of_packed T) checked","rfl checked")
    return text

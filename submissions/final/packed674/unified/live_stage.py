"""Replace the archived two-component BEEP front with the checked unary reduction."""

from grid_stage import _between, _replace

LIVE = """
theorem live_guard {α : Type} {b : Bool} {v : VF α} {pi : ByteArray} {tr : List NV}
    {out : α × List NV} (h : VF.guard b v pi tr = some out) : b = true := by
  cases b
  · cases h
  · rfl

theorem Accepted.live_ok {vk c : Digest} {pi : Proof} (h : Accepted L vk c pi) :
    Packed674.Unified.Terminal.liveOk = true := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rest⟩ := h.start
  obtain ⟨_,_,_,_,_,_,_,_,_,_,claim,_,_⟩ := after_seed rest
  unfold frontClaim at claim
  rw [Packed674.Unified.Terminal.Grid.observedDirect_eq] at claim
  unfold Packed674.Unified.Terminal.Grid.observed at claim
  exact live_guard claim

"""

OBSERVE = """theorem witness_observes (x : Hdr) (_reg : regChkB tiPure4 tiLeaf4Copy1 = true) :
    Observes (Front.frontClaim x) (frontWitness x) := by
  unfold Front.frontClaim frontWitness
  rw [Packed674.Unified.Terminal.Grid.observedDirect_eq]
  unfold Packed674.Unified.Terminal.Grid.observed Packed674.Unified.Terminal.Grid.retained
  refine Observes.guard (Observes.bind fun a => ?_)
  intro pi acc rest t dot h
  simp only [Packed674.Unified.Terminal.Grid.Captured.outputs_eq, VF.pure,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
  exact ⟨a.claim x,rfl,rfl,a.dot_ok x,a.mle x⟩

"""

SPEC = """open Packed674.Unified.Terminal

def frontProgram (x : Hdr) : VerifierProgram StackClaim6 :=
  Packed674.Unified.Terminal.Grid.front liveLay x

def frontFast (x : Hdr) : VF FClaim :=
  Packed674.Unified.Terminal.Grid.fastOpt liveCache.eval phiFastPure4 phiFastLeaf4 x

theorem tw_front (x : Hdr) (flag : Lvm6.V.flagB = true) (checked : liveOk = true) :
    TwinF FClaim.dec (frontProgram x) (frontFast x) := by
  unfold Lvm6.V.flagB at flag
  simp only [Bool.and_eq_true] at flag
  obtain ⟨⟨⟨⟨⟨⟨hg,_⟩,_⟩,kc₀⟩,kc₁⟩,_⟩,_⟩ := flag
  have hi := instOkB_dep_fast hg kc₀ kc₁ x
  have h := live_sound checked
  rw [frontFast, Packed674.Unified.Terminal.Grid.fastOpt_eq]
  exact Packed674.Unified.Terminal.Grid.fast_twin x
    (Packed674.Unified.Terminal.Matrix.Cache.correct h.1 h.2.2.2) hi.phi0 hi.phi1

"""

def live_stage(name: str, source: str) -> str:
    if name == "PackedBundle0308":
        return "import UnifiedDotDirect\n" + _between(
            source, "def factored (sp :", "def finishFactored",
            "def frontClaim := Packed674.Unified.Terminal.Grid.observedDirect\n\n")
    if name == "PackedBundle0338":
        end = "end Packed674.Front\n\nend ScopePackedDrive"
        return _replace(source, end, LIVE + end)
    if name == "PackedBundle0352":
        return _replace(source, "import PackedDot", "import PackedBundle0308")
    if name == "PackedBundle0353":
        source = _between(source, "section ScopePackedBEEPFrontClaim", "section ScopePackedExtInitScan", "")
        source = _between(source, "def frontWitness (x :", "def Observes ",
                          "def frontWitness := Packed674.Unified.Terminal.Grid.retained\n\n")
        source = _between(source, "theorem witness_observes ", "end\nend Packed674.BEEP\n\nend ScopePackedBEEPFrontCapture", OBSERVE)
        return _between(source, "def frontProgram (x :", "end\nend Packed674.BEEP\n\nend ScopePackedBEEPFrontSpec", SPEC)
    if name == "PackedNodeReplay":
        source = _between(source, "private theorem assoc ", "theorem frontWitness_replay ", "")
        return _between(source, "  have fast : frontFast", "  rw [fast] at rel", """  have checked : Packed674.Unified.Terminal.liveOk = true := by
    unfold frontWitness Packed674.Unified.Terminal.Grid.retained at ok
    exact Packed674.Front.live_guard ok
  have fast : frontFast x raw tr = some (cl,[]) := by
    have e := Packed674.Unified.Terminal.Grid.retained_eq x
    rw [checked] at e
    change _ = Packed674.Unified.Terminal.Grid.fastOpt Packed674.Unified.Terminal.liveCache.eval phiFastPure4 phiFastLeaf4 x at e
    unfold frontFast
    rw [← e]
    unfold VF.bind
    rw [show Packed674.Unified.Terminal.Grid.retained x raw tr = _ from ok]
    rfl
  have rel := tw_front x flag checked raw tr
""")
    return source

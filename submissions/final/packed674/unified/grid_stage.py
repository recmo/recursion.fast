"""Install the unary grid's knowledge potential and its extraction theorem.

Apply after repacking the pinned joint bundles. The sampled test and the
late extraction proof must refer to the very same front specification.
"""

TERMINAL = "Packed674.Unified.Terminal"
LIVE = f"{TERMINAL}.liveOk = true"
GOOD = f"{TERMINAL}.Grid.good {TERMINAL}.liveLay"
STATIC = "PhB.StaticB (iBdep x).Ti0 (iBdep x).Ti1 (iBdep x).acc"


def _replace(source, old, new, count=1):
    if source.count(old) != count:
        raise ValueError(f"unrecognized packed grid, expected {count} occurrences of {old!r}")
    return source.replace(old, new)


def _between(source, start, end, new):
    i = source.index(start)
    j = source.index(end, i)
    return _replace(source, source[i:j], new)


def grid_stage(name: str, source: str) -> str:
    if name == "PackedBundle0354":
        source = "import UnifiedGridSpec\nimport UnifiedInstance\n" + source
        source = _between(source, "def hasWord (h : List Ev)", "end\nend Packed674.BEEP.Grid",
                          "def initial : List Ev := [.commit 0 0 (fun _ => [])]\n\n")
        return _between(source, "def frob (i : ProgB.InstB)", "end\nend Packed674.BEEP.Grid",
                        f"""def gridSpec (x : Hdr) (s : Stack) (low : IsLowB s)
    (hs : {LIVE}) :
    Spec (frontProgram x)
      (fun _ => ¬ {GOOD} x s)
      (fun out _ => ¬ out.Holds 21 s) Params17BS.εIB_enn 0 0 :=
  {TERMINAL}.Grid.frontSpec x s low
    {TERMINAL}.liveLay ({TERMINAL}.live_sound hs).1

""")
    if name == "PackedBundle0356":
        return _replace(source, f"if hs : {STATIC} then", f"if hs : {LIVE} then")
    if name == "PackedBundle0362":
        source = _replace(source, f"(st : {STATIC})", f"(st : {LIVE})", 2)
        source = _replace(source, "GoodPB (iBdep x) s", f"{GOOD} x s")
        source = _replace(source, "S.start_V initial ⟨initial_word,bad⟩", "S.start_V initial bad")
        source = _between(source, "theorem Valid.static ", "attribute [local irreducible] BEEP.select", "")
        source = _replace(source, "GoodPB (iBdep (hdrView P17B (hdrBytesB a.front)))",
                          f"{GOOD} (hdrView P17B (hdrBytesB a.front))", 2)
        return _replace(source, "h.valid.static flag (h.live i).front", "(h.live i).front.live_ok")
    return source

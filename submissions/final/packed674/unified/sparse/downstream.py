"""Thread the physical input through the extractor and the logical proof through KS."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
HISTORY = "Chain.HistoryAt L (Chain.virtual π front) π e"
RESTORED = "Chain.HistoryAt L (Chain.virtual (Chain.sparseRestore π) front) (Chain.sparseRestore π) e"


def replace_once(text, old, new):
    assert text.count(old) == 1, (old, text.count(old))
    return text.replace(old, new)


def downstream(name, text):
    # Each recovery lemma inspects only live.clean and live.live.
    # The reader is indexed by the physical tape, whereas these facts
    # refer to the logical verifier transcript on the exact same log.
    if name in ("PackedBundle0343", "PackedBundle0344"):
        text = replace_once(text,
            "{vk : Digest} (live : LiveTranscript (Future.book plan) L vk c π)",
            "{vk : Digest} {logical : Proof} (live : LiveTranscript (Future.book plan) L vk c logical)")
    if name in ("PackedBundle0345", "PackedBundle0352", "PackedBundle0354"):
        text = replace_once(text,
            "{vk : Digest} (live : ∀ i, LiveTranscript (Future.book (plan i)) L vk c π)",
            "{vk : Digest} {logical : Proof} (live : ∀ i, LiveTranscript (Future.book (plan i)) L vk c logical)")
    if name == "PackedBundle0353":
        key = "section ScopePackedExtInit\n"
        text = replace_once(text, key, (HERE / "Transfer.lean").read_text() + "\n" + key)
        assert text.count(HISTORY) == 2
        text = text.replace(HISTORY, RESTORED)
    if name == "PackedBundle0354":
        i = text.index("theorem Scheduled.run ")
        j = text.index("end ScopePackedExtCascadeRun", i)
        s = replace_once(text[i:j], "(valid : a.Valid L π)",
                         "(valid : a.Valid L (Chain.sparseRestore π)) (wire : SparseInput π)")
        for n in "₀₁₂":
            for read in ("root", "high"):
                field = f"valid.layout.{read}{n}"
                s = replace_once(s, field, f"(wire.{read} {field})")
        text = text[:i] + s + text[j:]
    if name == "PackedExtCascadeTerminal":
        assert text.count("(h : a.Valid L π)") == 3
        text = text.replace("(h : a.Valid L π)",
                            "(h : a.Valid L (Chain.sparseRestore π)) (wire : SparseInput π)")
        text = replace_once(text, "((by decide : 19638 ≤ Wire.pathStart).trans h.layout.fits)",
                            "((by decide : 19638 ≤ 21224).trans wire.fits)")
        text = replace_once(text, "h.clean h.expanded h.hist", "h.clean (wire.front.trans h.expanded) h.hist")
        text = replace_once(text, "sched.run h cut", "sched.run h wire cut")
        text = replace_once(text, "h.expanded s got", "(wire.front.trans h.expanded) s got")
        text = replace_once(text, "obtained h hp", "obtained h wire hp")
        text = replace_once(text, "finish_obtained (c := c) h s", "finish_obtained (c := c) h wire s")
    if name == "PackedBundle0362":
        for decl in ("Paid.task", "Paid.scheduled"):
            i = text.index(f"theorem {decl} ")
            j = text.index(" := by", i)
            head = replace_once(text[i:j], "(r : Reader c π L)", "{ρ : Proof} (r : Reader c ρ L)")
            text = text[:i] + head + text[j:]
        text = replace_once(text, "theorem Paid.output (h : Paid a L π vk c u extra)",
            "theorem Paid.output (h : Paid a L (Chain.sparseRestore π) vk c u extra) (wire : SparseInput π)")
        text = replace_once(text, "(L := L) h.valid dom.1", "(L := L) h.valid wire dom.1")
    return text

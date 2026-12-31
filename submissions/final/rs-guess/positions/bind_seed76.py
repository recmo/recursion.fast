"""Bind the two expansion endpoints in the recovered 7/6 Fiat–Shamir seed."""
from pathlib import Path


def bind_seed(terminal: Path):
    public = terminal / "public.rs"
    module = terminal / "mod.rs"
    source = public.read_text()
    calls = module.read_text()
    edits = [
        ("public::seed(&header,&reveal)", "public::seed(&header,&reveal,&draws)"),
        ("public::seed(header,reveal)", "public::seed(header,reveal,&draws)"),
    ]
    signature = "pub fn seed(header:&[u8],wire:&[u8])->Vec<u8>"
    updated = "pub fn seed(header:&[u8],wire:&[u8],draws:&[Digest])->Vec<u8>"
    suffix = "&header[..56],wire].concat()"
    # The preceding state digest occupies 32 bytes. Align the endpoints
    # at byte offsets 160 and 192 of the actual oracle request.
    bound = "&header[..56],wire,&[0],&draws[6],&draws[10]].concat()"
    if "WHIR-P76-R" not in source:
        raise ValueError(f"{public}: expected a recovered schedule")
    # The sorted extractor indexes 229-byte leaf requests. Keep the
    # compressed proof unchanged and hash two of the omitted zero lanes.
    tree = terminal / "tree.rs"
    rows = tree.read_text()
    if "ROW - SUFFIX" in rows:
        tree.write_text(rows.replace("ROW - SUFFIX", "ROW - 32", 1))
    elif "ROW - 32" not in rows:
        raise ValueError(f"{tree}: unexpected first leaf width")
    # Only mode 2 leaves the high coefficient in place. Keep mode 0
    # when the high slot is zero so canonical repacking still agrees.
    packing = terminal / "packing.rs"
    pack = packing.read_text()
    old = "[(0x40,3,32,16), (0xc0,2,22,16), (0x80,2,22,0)]"
    new = "[(0x80,2,22,0)]"
    if old in pack:
        pack = pack.replace(old, new).replace(
            "if end < MIN || (high != 0 && !zero)", "if end < MIN || zero")
        packing.write_text(pack)
    if new not in pack or "if end < MIN || zero" not in pack:
        raise ValueError(f"{packing}: unexpected transport modes")
    if updated in source and bound in source and all(calls.count(b) == 1 for _, b in edits):
        return
    if source.count(signature) != 1 or source.count(suffix) != 1:
        raise ValueError(f"{public}: unexpected seed implementation")
    for old, new in edits:
        if calls.count(old) != 1:
            raise ValueError(f"{module}: expected one {old!r}")
        calls = calls.replace(old, new)
    public.write_text(source.replace(signature, updated).replace(suffix, bound))
    module.write_text(calls)

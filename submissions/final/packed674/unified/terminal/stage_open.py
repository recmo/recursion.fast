"""Generate the terminal module against the pinned packed opening kernel."""
import ast
from pathlib import Path
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent

def stage(crates, dest):
    src = crates / "r3core/examples/packed674"
    dest.mkdir(parents=True, exist_ok=True)
    for name in ("typed", "typed_sum", "sponge", "sponge_gkr", "stack"):
        s = (here / f"{name}.rs").read_text()
        # The driver also contains the intermediate reductions under these
        # names. Only format, rows and keccak are shared at the crate root.
        if name != "stack":
            s = s.replace("use crate::", "use super::")
        (dest / f"{name}.rs").write_text(s)
    with (dest / "tau.rs").open("w") as f:
        subprocess.run([sys.executable, "-B", here.parent.parent / "joint/native/tau.py",
                        crates / "../../submissions/final/lean/Lvm6TowerBridge.lean"], stdout=f, check=True)
    main = (src / "main.rs").read_text()
    main = main[:main.index("mod entry;")]
    main = main[:main.index("fn transcript(")] + main[main.index("struct Commitment {"):]
    main = main[:main.index("fn prove(")] + main[main.index("fn open("):]
    main = main[:main.index("fn verify(")] + main[main.index("fn read_opening("):]
    main = main[:main.index("mod bridge;")] + """
mod bridge;
mod tree;
mod front;
mod native;
mod wire;
mod signed;
mod stack;
mod typed;
mod typed_sum;
mod sponge;
mod sponge_gkr;
""" + main[main.index("const N:"):]
    (dest / "mod.rs").write_text(main + (here / "open.rs").read_text())
    for name in ("bridge", "tree", "native"):
        shutil.copyfile(src / f"{name}.rs", dest / f"{name}.rs")
    capture = (src / "signed.rs").read_text().split("struct Replay")[0]
    (dest / "signed.rs").write_text(capture)

    slots = ast.literal_eval("[" + (src / "slots.rs").read_text().split("= &[")[1].split("];")[0] + "]")
    cut = slots.index((3, 6))
    row = [(0, 4), (3, 7)]
    tail = [(0, 2), (3, 7), (0, 62), (3, 20)]
    assert slots[cut:] == [(3, 6)]*21 + row*43 + tail
    slots = slots[:cut] + [(3, 6)]*20 + row*20 + [(0, 6), (3, 7)] + row*21 + tail
    assert sum(n for op,n in slots if op==3) == 989
    assert sum(n for op,n in slots if op==0) == 760
    assert 24 + sum(8 if op==3 else 8*n for op,n in slots) == 7224
    (dest / "slots.rs").write_text("const SLOTS: &[(usize, usize)] = &" + repr(slots) + ";\n")
    front = (src / "front.rs").read_text()
    for old,new in (("1002","989"),("6104","6088"),("7256","7224"),
                    ("6224","6208"),("7248","7216"),("7255","7223"),("six","nineteen")):
        assert old in front
        front = front.replace(old,new)
    (dest / "front.rs").write_text(front)
    # The seed and each fixed portion of the opening have the same size
    # as before. Only their absolute offsets change by the front delta.
    wire = (src / "wire.rs").read_text()
    for n in (6224,21752,7440,13080,19352):
        assert f"{n:_}" in wire
        wire = wire.replace(f"{n:_}",f"{n-16:_}")
    (dest / "wire.rs").write_text(wire)

if __name__ == "__main__":
    stage(*(Path(x).resolve() for x in sys.argv[1:]))

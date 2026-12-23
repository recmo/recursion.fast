"""Connect the joint witness and opening only in the terminal prove_b frame."""
from pathlib import Path
import re
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
import assemble
from splice import patch, TIERS

def install(src, dst, tier, engine, steps):
    patch(src,dst,tier,engine)
    text = assemble.inject(dst.read_text(),tier,2*(steps-2),engine)
    start = text.index(f"7prove_b7prove_b_lvm_{tier}:")
    end = text.index(".cfi_endproc",start)
    frame = text[start:end]
    def hook(frame,symbol,replacement):
        pattern = rf"\tcallq\t\w+{symbol}\w*_lvm_{tier}\n"
        frame,n = re.subn(pattern,replacement,frame)
        if n!=1:
            raise ValueError((tier,symbol,n))
        return frame
    frame = hook(frame,"SpongeChain10write_y_at",f"    callq joint_fill_lvm_{engine}\n")
    regs = ["rdi","rsi","rdx","rcx","r8","r9"]
    save = "".join(f"    pushq %{r}\n" for r in regs)
    restore = "".join(f"    popq %{r}\n" for r in reversed(regs))
    frame = hook(frame,"prove13prove_typed_b",lambda m:
                 save + f"    callq joint_typed_lvm_{engine}\n" + restore + m[0])
    frame = hook(frame,"claim10frob_end_b",f"    callq joint_open_lvm_{engine}\n    ud2\n")
    dst.write_text(text[:start]+frame+text[end:])

if __name__ == "__main__":
    src,dst = map(Path,sys.argv[1:3])
    steps = int(sys.argv[3])
    if not 3 <= steps <= 16:
        raise ValueError(steps)
    for tier in TIERS:
        file = f"prover-{tier}.s"
        engine = "pack" if tier=="v4" and "--portable" not in sys.argv else "portable"
        install(src/file,dst/file,tier,engine,steps)

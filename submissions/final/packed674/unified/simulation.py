"""Generate the actual-log simulation for the unified opening walk."""
from pathlib import Path
import re
import sys
from front import section


def generate(src):
    pre = """import UnifiedForest
import UnifiedDecoderSound
import UnifiedSeed
import UnifiedRefinement

namespace Packed674.FiatShamir
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
open Lvm6.Inner4Ary.Whir4Ext
"""
    pre += section(src, "open RecursionFast", "/-! ## 1.")
    pre += """private theorem bl_len (b : ByteArray) : (Lvm.Replay.bl b).length = b.size := rfl
"""
    s = section(src, "open Lvm6.V (Val replay replayP tt", "/-- Elementwise correspondence between")
    s += section(src, "private theorem forall₂_snoc4", "def openBufAlignedAux4")
    s = s[:s.rfind("/--")]
    s += "\n"+section(src, "private theorem rds_nil_of_buf_zero", "/-- Concrete proof/log trace correspondence")
    s = re.sub(r"\bHdr4\b", "Pair", s)
    return pre+s.replace("if_neg", "ite_eq_right")+Path(__file__).with_name("RecoveryAt.lean.in").read_text()+"\nend Packed674.FiatShamir\n"


if __name__ == "__main__":
    print(generate(Path(sys.argv[1]).read_text()), end="")

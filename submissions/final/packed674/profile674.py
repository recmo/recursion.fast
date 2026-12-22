"""Generate exact #674 source excerpts for the current contract profile checks."""
from pathlib import Path
from hashlib import sha256

root = Path(".lake/674work/submissions/final/lean")
src = (root/"Lvm6Params17BS.lean").read_bytes()
assert sha256(src).hexdigest()=="42a04a6edbee39133574c53e6d965119aff8d0357fa073d285e8e20f31ba08ea"
lines=src.decode().splitlines()
def extract(a,b):
    return "\n".join(lines[a-1:b])
print("""import RecursionFast.Contract.Security
namespace Packed674
open RecursionFast
set_option exponentiation.threshold 16384
set_option maxHeartbeats 1500000
namespace Original""")
print(extract(34,34))
print((root/"BipartiteMerkle.lean").read_text().splitlines()[146])
print("theorem legacy_cap_incompatible : ¬ (logCap ≤ logCapBound) := by decide +kernel")
print("end Original")
print("namespace Revised")
print(extract(34,52).replace("logCapBits : ℕ := 96", "logCapBits : ℕ := 120"))
print(extract(245,266))
print(extract(277,280))
print(extract(288,297))
print("""theorem compatible : logCap ≤ 2 ^ logCapBits := by decide +kernel
theorem widths :
    ([31,30,29].all fun b => mchgDepthOK b (mchgCapOfBytes b)) = true := by decide +kernel
theorem debit : epsIBNum + 19 * 2^logCapBits * 2^139 / 2^256 = 2047 := by decide +kernel
namespace Params17B""")
for line in (root/"Lvm6Params17B.lean").read_text().splitlines():
    if line.startswith(("def residualLog :", "def stackLog :")):
        print(line)
print("end Params17B\nopen Params17B")
print(extract(395,405))
print("""-- Even allowing arbitrary rate exponents, the old shape cannot express the new stack.
theorem must_replace_shape (r s t : ℕ) :
    shapeOKOf r [(15,r,4,0,[]),(11,s,4,0,[]),(7,t,4,0,[])] = false := by
  simp [shapeOKOf, stackLog]
end Revised
end Packed674""")

"""Generate a Lean check comparing all 64 packed input basis vectors."""
from pathlib import Path
import re

rust = Path(".lake/674work/src/crates/verifier/src/subdomain.rs").read_text()
basis = re.findall(r"0x[0-9a-fA-F]+", rust.split("pub const BASIS:",1)[1].split("];",1)[0])
assert len(basis) == 64
print("import Subfield32Domain\nopen Lvm6.Subfield32")
print("set_option maxRecDepth 10000\nset_option maxHeartbeats 8000000")
for j, v in enumerate(basis):
    print(f"example : encode (2^{j}) = {v} := by decide")

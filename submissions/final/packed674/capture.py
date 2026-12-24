"""Generate a development-only stack export from the archived v2 test driver.

The result runs only test-16steps with toy signatures, terminating at the
terminal commitment. Never install this diagnostic binary as a submission.
"""
from pathlib import Path
from hashlib import sha256
import sys
src=Path(sys.argv[1]).read_bytes()
assert sha256(src).hexdigest()=="6bc6c67ea964ad50084323b5be06c16d431201468433d7ee4e8cf997378a0492"
s=src.decode()
start=s.index('_RNvNtCs74BPvgit5TZ_11lvm6_prover7prove_b7prove_b_lvm_v2:\n')
at=s.index('\tcallq\t_RNvNtCs8MChEor8UoR_6r3core5open612commit0_impl_lvm_v2\n',start)
assert s[:at].count('\n') == 195711
# Two 8-byte stack slots are live at this call. The same header pointer
# feeds Transcript::start immediately after the old commitment.
assert 'movq\t1776(%rsp), %rcx' in s[at:at+2500]
out=s[:at]+'''\tmovq %r8, %rdi
    movq %r9, %rsi
    movq 1792(%rsp), %rdx
    callq export_fixture
    ud2
''' +s[at:]
Path(sys.argv[2]).write_text(out)

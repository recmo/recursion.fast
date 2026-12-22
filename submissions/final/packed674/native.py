"""Instrument only the archived public test-16steps driver for front replay."""
from hashlib import sha256
from pathlib import Path
import sys
src = Path(sys.argv[1]).read_bytes()
assert sha256(src).hexdigest() == "6bc6c67ea964ad50084323b5be06c16d431201468433d7ee4e8cf997378a0492"
lines = src.decode().splitlines(True)
def before(n, marker, code):
    assert marker in lines[n-1]
    lines[n-1] = code + '\n' + lines[n-1]
if len(sys.argv) > 3:
    assert sys.argv[3:] == ["--cached"]
    before(106899, "prove_leaf4", """
    movq %rsp,%rdi
    callq restore_children
    jmp .LBB221_864""")
before(109189, '$131072, %esi', '''
    movq %rsp,%rdi
    callq save_children''')
# to_file returns a Rust Vec via the hidden first argument.
lines += ['''
.text
.globl read_signed
read_signed:
    jmp _RNvNtCs74BPvgit5TZ_11lvm6_prover6format9from_file_lvm_v2
.globl write_signed
write_signed:
    jmp _RNvNtCs74BPvgit5TZ_11lvm6_prover6format7to_file_lvm_v2
''']
assert '12commit0_impl' in lines[195711]
lines[195711] = '''
    movq %r8,%rdi
    movq %r9,%rsi
    movq 1792(%rsp),%rdx
    callq compare_stack
'''
before(195817, '3648(%rsp)', '''
    leaq 24(%rbx),%rdi
    callq start_packed
    movq 3968(%rsp),%r15
    movq $0,464(%rsp)
    movq $8,472(%rsp)
    movq $0,480(%rsp)
    jmp .LBB327_1046''')
before(198149, 'Timespec3now', '''
    movq 1368(%rsp),%rdi
    addq $24,%rdi
    leaq 1208(%rsp),%rsi
    leaq 2608(%rsp),%rdx
    callq save_front
    movq %rax,%r9
    leaq 272(%rsp),%rdi
    movq 1368(%rsp),%rsi
    addq $24,%rsi
    leaq 1824(%rsp),%rdx
    leaq 1640(%rsp),%rcx
    leaq 3632(%rsp),%r8
    leaq 512(%rsp),%rax
    movb $0,32(%rax)
    subq $8,%rsp
    pushq %rax
    pushq $0
    pushq $2
    callq _RNvNtCs8MChEor8UoR_6r3core5open69open_impl_lvm_v2
    ud2''')
# Replace only the B branch's threshold. The test stops just after
# materializing the two batched claims, before any old WHIR use.
assert '$1458546076390982' in lines[889311]
lines[889311] = lines[889311].replace('1458546076390982','1350901668993603')
before(890366, '.460(%rip)', """
    cmpb $0,packed_active(%rip)
    je 1f
    leaq 3088(%rsp),%rdi
    movq 104(%rsp),%rsi
    movq %r12,%rdx
    callq save_terms
    ud2
1:""")
Path(sys.argv[2]).write_text(''.join(lines))

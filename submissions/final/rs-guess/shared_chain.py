"""Specialize the checked 15/12/9 scanner for the compact shared prefix."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent


def tag_log():
    """Relocate serialized roots and high polynomials, including the answer tag."""
    text = (HERE / 'TagLog.lean').read_text()
    for before in (5800, 6872, 11744, 6808, 11680, 15784, 19568):
        assert str(before) in text
        text = text.replace(str(before), str(before - 1344))
    return (text[text.index('/- Adapted'):]
            .replace('ticketWord = 2106', 'ticketWord = 1938')
            .replace('Front.expand', 'Columns14.SharedLayout.expand'))


def generate():
    src = (HERE / 'JointMachine.lean').read_text()
    plan = (HERE / 'SharedPrefix.lean').read_text()
    header = src[:src.index('/-- Each opening nonce')].replace('import TagLog', 'import ColumnInputs')
    header = header.replace('/- Trial specialization', tag_log() + '\n/- Trial specialization')
    terminal = src[src.index('namespace Packed674.Columns14.Tagged'):
                   src.index('#print axioms Packed674.Columns14.Tagged.program_size')].replace('JointChain', 'SharedChain')
    fields = plan[plan.index('theorem fields_length'):plan.index('def virtualPrefix')]
    fields = fields.replace('2020', '2236').replace('60682', '72500').replace('82902', '99000')
    # Dense.virtualOf has a fixed 2236-word window. No replay span may
    # depend on padding. The unused scanner slots follow all live pairs.
    src = ('import SharedPrefix\n' + header +
           'def fields := SharedPrefix.fields ++ List.replicate 216 (0,65)\n\n' +
           fields + src[src.index('end Packed674.Columns14.JointPrefix'):
                        src.index('namespace Packed674.Columns14.Tagged')])
    src = src[:src.index('/-- The first batch')] + '''def schedule : List Span := SharedLayout.replay

theorem live : schedule.all (fun m => decide (m.1 + m.2 ≤ 2020 * 8)) := by decide +kernel

''' + src[src.index('theorem lengths'):]
    src = src[:src.index('theorem target_eq')] + '''def padded (logical front : Proof) :=
  SharedPrefix.virtualPrefix logical front ++ ByteArray.mk (Array.replicate 1728 0)

def logicalTape (logical front : Proof) := padded logical front ++ logical.extract 17888 logical.size

''' + src[src.index('theorem target_eq'):]
    for old, new in [
        ('JointPrefix', 'SharedDense'), ('JointChain', 'SharedChain'),
        ('= 325', '= 271'), ('< 325', '< 271'),
        ('0 => 204 | 1 => 256 | 2 => 308', '0 => 150 | 1 => 202 | 2 => 254'),
        ('≤ 308', '≤ 254'), ('Plan.code', 'SharedPlan.code'), ('Plan.read', 'SharedPlan.read'),
        ('patchAt_sem 709', 'patchShared_sem 547'), ('crossAddr', 'sharedAddr'),
        ('(54,2)', '(55,1)'), ('= virtualPrefix logical front', '= padded logical front'),
        ('target (virtual logical front)', 'target (logicalTape logical front)'),
        ('virtual14,virtual,← same', 'virtual14,logicalTape,← same'),
    ]:
        if old not in src:
            raise ValueError(f'joint template no longer contains {old}')
        src = src.replace(old, new)
    return src + terminal + '''#print axioms Packed674.Columns14.Tagged.program_size
#print axioms Packed674.Columns14.SharedChain.stage_sem
#print axioms Packed674.Columns14.SharedChain.target_eq
'''


if __name__ == '__main__':
    Path(sys.argv[1]).write_text(generate())

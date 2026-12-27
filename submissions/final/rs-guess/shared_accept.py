"""Generate the shared-reader acceptance lemmas for either authentication format."""
from pathlib import Path
import argparse

HERE = Path(__file__).resolve().parent


def generate(bits):
    reader = 'BitReader' if bits else 'SharedReader'
    machine = (HERE / 'JointMachine.lean').read_text()
    src = machine[machine.index('/-! ## Accepted trial openings'):]
    src = src.replace('Columns14.Trial', 'Columns14.' + reader)
    src = src.replace('namespace Packed674.Columns14.' + reader,
                      'namespace Packed674.Columns14.' + reader + '\nopen Packed674.Columns14.Trial')
    for word in ('expand', 'packedSize', 'logicalSize', 'simple_schedule', 'schedule'):
        src = src.replace('Front.' + word, 'SharedLayout.' + word)
    for old, new in [
        ('decode SharedLayout.packedSize', 'Trial.decode SharedLayout.packedSize'),
        ('trialSeed decode Recover9.splice', 'trialSeed Trial.decode Recover9.splice'),
        ('len,SharedLayout.logicalSize]', 'len,SharedLayout.logicalSize]; omega'),
        ('Recover9.omitted', 'omitted'), ('Recover9.splice', 'spliceShared'),
        ('Compact.capture Compact.eval', 'SharedLayout.capture'),
        ('Compact.capture', 'SharedLayout.capture'),
        ('shortFrontBytes + 16', 'SharedLayout.packedSize + 16'),
    ]:
        if old not in src:
            raise ValueError(f'joint template no longer contains {old}')
        src = src.replace(old, new)
    header = '''import SharedChain
import READER

namespace Packed674.Columns14.SharedLayout
open RecursionFast
set_option autoImplicit false
theorem expand_size {pi front : ByteArray} (h : expand pi = some front) :
    front.size = logicalSize := by
  simp only [expand,bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,_,_,v,_,_,guarded,he⟩ := h
  change some v.1 = some front at he
  cases he
  unfold guard at guarded
  split at guarded
  next ok => exact ok.2.2
  next => cases guarded

theorem simple_schedule : schedule.all Front.simple := by decide +kernel
end Packed674.Columns14.SharedLayout

namespace Packed674.Columns14.READER
open RecursionFast Lvm Lvm6 Lvm6.CombinedCert
theorem query_bound (vk : Digest) (H : ByteArray → Digest) (c : Digest) (π : Proof) :
    ((verify vk c π).queries H).length ≤ Lvm.T.qVlvm := by
  unfold verify
  split
  · simp [OProg.queries]
  dsimp only
  split
  · simp [OProg.queries]
  · exact limit_queries H _ _

end Packed674.Columns14.READER

'''.replace('READER', reader)
    entry = (HERE.parent / 'lean' / 'ColumnSubmission.lean').read_text()
    head = entry.index('/-- Only tag 3')
    body = entry[entry.rindex('section\nnamespace Packed674.Columns14', 0, head):head]
    body = body.replace('namespace Packed674.Columns14\n', 'namespace Packed674.Columns14.SharedEntry\n')
    joint = (HERE / 'joint_cert.py').read_text()
    layout = joint[joint.index('def sameSlices '):joint.index("'''", joint.index('def sameSlices '))]
    body += layout + entry[head:entry.index('/-- Out-of-domain search', head)]
    for old, new in [
        ('Front.expand', 'SharedLayout.expand'),
        ('JointPrefix.replayPrefix', 'SharedDense.replayPrefix'),
        ('Machine.Chain.virtualPrefix', 'SharedChain.padded'),
        ('Trial.unpack', reader + '.unpack'),
        ('hdrKey6BC pi = vk then', 'hdrKey6BC pi = vk ∧ layout pi = true then'),
        ('verifyFast14', reader + '.verify'),
        ('queriesFast14 H k d p', reader + '.query_bound k H d p'),
        ('Accepted L vk c pi fastCheck', 'layout pi = true ∧ (' + reader + '.verify vk c pi).runLog L = some true'),
        ('guard.2.2,fast_accepted ok', 'guard.2.2.1,guard.2.2.2,ok'),
    ]:
        if old not in body:
            raise ValueError(f'entry template no longer contains {old}')
        body = body.replace(old, new)
    return header + src + '\n' + body + '''end Packed674.Columns14.SharedEntry
end
#print axioms Packed674.Columns14.SharedEntry.query_bound
#print axioms Packed674.Columns14.SharedEntry.terminal_accepted
'''


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('destination', type=Path)
    parser.add_argument('--bits', action='store_true')
    args = parser.parse_args()
    args.destination.write_text(generate(args.bits))

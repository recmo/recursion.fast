"""Retarget the packed reader and bounded extractor to the unary front.

Patch the pinned joint bundle, before applying semantic front replacements.
The CLI writes only modules which change. It also accepts unbundled sections.
"""
import argparse
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent

# Absolute wire offsets past the packed front move by two words. Virtual
# replay offsets past the logical front move by four words. The virtual
# prefix still covers 2,283 words, so copy four more words from the disk
# tail. Those extra four slots are outside the replay spans.
WIRE = {n: n-16 for n in (6224, 6264, 6360, 6408, 6416, 7232, 7296, 7336, 7432,
                          12056, 12872, 12936, 12976, 13072, 16416, 19280, 21752)}
VIRTUAL = {n: n-32 for n in (7256, 7392, 7448, 8264, 8368, 13088, 13904, 14008, 17448)}
POSITION = {n: n-2 for n in (181, 213, 214, 231, 262, 266, 267, 284, 315, 318, 319, 336, 337)}
POSITION[1348] = 4*335
GEOMETRY = {**WIRE, **VIRTUAL, 1032: 1016, 5384: 5368, 17232: 17248, 6104: 6088}
# Only modify these sections. Other instances of 213 and 214 are machine
# registers. Other occurrences of 261 are Merkle query sizes.
CHAIN = set('''ExtChainScan ExtChainTab ExtChainAnswers HistoryPrefix ExtChainHistory
ExtChainCopy HistoryFront HistoryClaim HistoryPlan HistoryPacket HistoryMix BEEPDrawSites
HistoryWeight BEEPDrawHistory BEEPGridLayout BEEPMiddleWeight ExtChain'''.split())
OFFSETS = set('''HighGuard Transcript ExtChainBits ExtChainTab ExtChainSlots ExtChainExpand
ExtChainPatch Entry ExtInput ExtChainVirtual ExtChainView ExtChainFront ExtChainRound
ExtChainFolds ExtRoot ExtChainBridge BEEPLive ExtChainHistory ExtLayout HistoryFront
HistoryClaim HistoryPacket HistoryMix BEEPSeedAuth BEEPSeedOffsets BEEPDrawHistory BEEPFourAt BEEPMixInput
BEEPMiddleWeight ExtChainRecover'''.split())


def numbers(source, changes):
    return re.sub(r"\b\d+\b", lambda m: str(changes.get(int(m[0]), m[0])), source)


def front(source):
    codec = (HERE / 'UnifiedCodec.lean').read_text()
    layout = codec[codec.index('def typed :'):codec.index('theorem layout :')]
    layout = layout.replace('def typed :', 'def unaryTyped :').replace('++ typed ++', '++ unaryTyped ++')
    layout = layout.replace('def body :', 'def unaryBody :')
    expand = codec[codec.index('def expand ('):codec.index('end Packed674.Unified.Codec')]
    expand = expand.replace(' in body do', ' in unaryBody do')
    start = source.index('-- Header bytes 1..6')
    proof = source.index('set_option maxRecDepth 10000 in', start)
    body = source.index('def expand (', proof)
    end = source.index('-- The two OOD claims', body)
    return source[:start] + layout + source[proof:body] + expand + '\n' + source[end:]


def section(key, source):
    if key == 'Front':
        return front(source)
    changes = {}
    if key in CHAIN:
        changes.update(POSITION)
    if key in OFFSETS:
        changes.update(GEOMETRY)
    if key == 'ExtInput':
        # The third high polynomial starts immediately after the final
        # four folds, independently of the size of the virtual workspace.
        changes[17232] = 17216
    if key == 'ExtChainSlots':
        changes.update({763: 761, 1002: 989})
        source = source.replace('frontSpec.toList.extract 6 268', 'Front.unaryBody.toList')
    if key in ('ExtChainSlots', 'ExtChainExpand'):
        changes.update({778: 776, 795: 793, 1359: 1363})
        source = source.replace('← Array.forIn_toList,Array.toList_extract', '← Array.forIn_toList')
    return numbers(source, changes) if changes else source


def repack(name: str, source: str) -> str:
    """Return one patched Lean module, preserving all unrelated sections."""
    key = Path(name).stem.removeprefix('Packed')
    if not key.startswith('Bundle'):
        return section(key, source)
    def apply(m):
        return section(m[1], m[0])
    return re.sub(r'^section ScopePacked(\w+)\n.*?^end ScopePacked\1\b', apply, source, flags=re.M | re.S)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('base', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    for path in sorted(args.base.glob('Packed*.lean')):
        src = path.read_text()
        result = repack(path.stem, src)
        if result != src:
            (args.output / path.name).write_text(result)
            print(path.stem)


if __name__ == '__main__':
    main()

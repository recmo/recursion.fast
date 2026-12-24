"""Restrict a single terminal binary to its compiled CPU feature set."""
from pathlib import Path
import sys


def guard(text, cpu):
    # This gate precedes setup, self-tests and every variant override. All
    # paths can therefore share the same terminal, including the v2 parent.
    assert text.count('.Lfeat_done:\n') == 1
    assert text.count('0x00982201') == 2
    text = text.replace('0x00982201', '0x00982203')
    if cpu == 'v4':
        # The dispatcher's fast variant also checks VBMI, GFNI and VPCLMULQDQ.
        mask, features = 4, 'x86-64-v4 + PCLMULQDQ + VBMI + GFNI + VPCLMULQDQ'
        assert 'andl\t$0x502, %eax' in text
    elif cpu == 'v3':
        mask, features = 16, 'x86-64-v3 + PCLMULQDQ'
        anchor = '\t# x86-64-v4: leaf 7'
        assert text.count(anchor) == 1
        text = text.replace(anchor, '\torl\t$16, %r15d\n' + anchor)
    else:
        raise ValueError(cpu)
    text = text.replace('.Lfeat_done:\n', f'.Lfeat_done:\n\ttestl ${mask}, %r15d\n\tjz .Lunsupported_terminal\n')
    start = text.index('\t# below x86-64-v2:')
    end = text.index('\tmovl\t$1, %eax', start)
    text = text[:start] + '.Lunsupported_terminal:\n' + text[end:]
    start = text.index('.Lnocpu:\n') + len('.Lnocpu:\n')
    end = text.index('.Lnocpu_end:', start)
    return text[:start] + f'\t.ascii "unified terminal requires {features}\\n"\n' + text[end:]


if __name__ == '__main__':
    root, cpu = Path(sys.argv[1]), sys.argv[2]
    with (root/'unified-accelerated.s').open('rb') as f:
        f.seek(-256, 2)
        assert f'# terminal-cpu={cpu}'.encode() in f.read().splitlines()
    path = root/'dispatch.s'
    path.write_text(guard(path.read_text(), cpu))

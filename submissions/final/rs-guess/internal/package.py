"""Stage only the Lean sources reachable from the private challenge, without building."""
import argparse
from graphlib import TopologicalSorter
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def package(packed, dest, bank):
    legacy = (packed / "UnifiedCertificate.lean").read_text()
    if "def terminalWords : Nat := 455899" not in legacy:
        raise ValueError("use the corrected bit_stage.py legacy terminal size")
    with tempfile.TemporaryDirectory() as work:
        gen = Path(work) / 'generated'
        for tool in ('extractor.py', 'binding.py'):
            subprocess.run([sys.executable, HERE / tool, packed, gen], check=True)
        sources = [packed, HERE, gen]
        if bank == 1600:
            overlay = Path(work) / 'split'
            subprocess.run([sys.executable, HERE / 'split.py', packed, gen, overlay], check=True)
            sources.append(overlay)
        files = {f.stem: f for directory in sources for f in directory.glob('*.lean')}
        deps = {}
        todo = ['PrivateSolution']
        while todo:
            mod = todo.pop()
            if mod in deps:
                continue
            imports = re.findall(r'^\s*(?:public +)?import +(\w+)', files[mod].read_text(), re.M)
            deps[mod] = sorted(set(imports) & files.keys())
            todo.extend(deps[mod])
        if 'Solution' in deps or 'PrivateSubmission' not in deps:
            raise ValueError('unexpected challenge dependencies')
        if 'CheckPrivate' in deps or 'SharedFixture' in deps:
            raise ValueError('test module in challenge dependencies')
        order = list(TopologicalSorter(deps).static_order())
        dest.mkdir()
        for mod in order:
            name = 'Solution' if mod == 'PrivateSolution' else mod
            (dest / f'{name}.lean').write_bytes(files[mod].read_bytes())
        print(f'{bank}/{1895-bank}: {len(order)} modules, {sum(files[m].stat().st_size for m in order)} bytes')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--packed', type=Path, help='cached bit-packed Lean sources')
    parser.add_argument('dest', type=Path, help='new Lean source directory')
    parser.add_argument('--split', type=int, choices=(1841, 1600), default=1841)
    args = parser.parse_args()
    if args.packed:
        package(args.packed, args.dest, args.split)
    else:
        with tempfile.TemporaryDirectory() as work:
            packed = Path(work) / 'bits'
            subprocess.run([sys.executable, '-B', HERE.parent / 'package_shared.py',
                            packed, '--bits'], check=True)
            package(packed, args.dest, args.split)

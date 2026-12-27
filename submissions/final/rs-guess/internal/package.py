"""Stage only the Lean sources reachable from the private challenge, without building."""
import argparse
from graphlib import TopologicalSorter
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def schedule(sources):
    """Shorten the dependency chain without changing the verifier or proofs."""
    # The shared arithmetic reduction uses the matrix and the front phases.
    # Decoding a proof also needs the layout, which depends on the extractor.
    marker = "namespace Packed674.Columns14.SharedLayout"
    core, capture = sources["SharedCompact"].split(marker)
    sources["SharedCore"] = core.replace("import SharedLayout", "import CompactEval")
    sources["SharedCompact"] = "import SharedCore\nimport SharedLayout\n\n" + marker + capture
    sources["SharedShift"] = sources["SharedShift"].replace("import SharedCompact", "import SharedCore")

    # Each intermediate file has a single importer. Keep the final name
    # and isolate local options and open declarations in named sections.
    chains = [
        "PrivateBatch ParentValue PrivateRounds ParentBits ParentPayload ParentTower PrivateFront PrivateCapture",
        "PrivateTrace PrivateUnpack PrivateSeed PrivateAcceptance PrivateAccepted",
        "PrivateRoutes PrivatePolicy PrivateExceptions",
        "ExtraLinear ExtraPages",
        "ExtraCombined PrivateDefect PrivateReads ParentCoefficient ParentLoop ParentEvaluation PrivateLoops",
        "PrivateDigest PrivateScale PrivateEndpoint PrivateMasks PrivateCoords PrivateGroup PrivateSegments PrivateAlignment PrivateOpening",
        "PrivateView PrivateHistory",
        "PrivateExecuted PrivateBytes",
        "PrivateOutsidePaths PrivateOutsideSupport",
        "PrivateHidden PrivatePulls",
        "PrivatePayload PrivateFrontData",
    ]
    for chain in chains:
        names = chain.split()
        bodies = []
        imports = []
        for i, name in enumerate(names):
            src = sources[name]
            deps = re.findall(r"^import +(\w+)", src, re.M)
            if i:
                if deps != [names[i-1]]:
                    raise ValueError(f"Changed imports in {name}")
            else:
                imports = deps
            if name != names[-1]:
                uses = [m for m, s in sources.items() if re.search(rf"^import +{name}$", s, re.M)]
                if uses != [names[i+1]]:
                    raise ValueError(f"Cannot combine {name} with users {uses}")
            body = re.sub(r"^import +\w+\n", "", src, flags=re.M)
            bodies.append(f"section Scope{name}\n{body.rstrip()}\nend Scope{name}\n")
        for name in names[:-1]:
            del sources[name]
        sources[names[-1]] = "".join(f"import {m}\n" for m in imports) + "\n".join(bodies)
    return sources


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
        sources = schedule({m: files[m].read_text() for m in order})
        dest.mkdir()
        for mod, text in sources.items():
            name = 'Solution' if mod == 'PrivateSolution' else mod
            (dest / f'{name}.lean').write_text(text)
        print(f'{bank}/{1895-bank}: {len(sources)} modules, {sum(len(text.encode()) for text in sources.values())} bytes')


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

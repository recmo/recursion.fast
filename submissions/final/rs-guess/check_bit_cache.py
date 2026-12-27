"""Check the bit reader and machine with compatible cached Lean dependencies.

Pass two Lake work trees (whole-byte and bit-packed), a dedicated cache
directory and the Lean command. Set LEAN_PATH to the organizer dependencies
only. Never invokes Lake, generates a badge or builds the full certificate.
"""
import argparse
import graphlib
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

ROOTS = {'SharedAcceptance', 'SharedPipeline', 'BitWire'}
LIB = Path('.lake/build/lib/lean')


def closure(names, graph):
    seen = set(names)
    stack = list(seen)
    while stack:
        extra = graph[stack.pop()] - seen
        stack.extend(extra)
        seen.update(extra)
    return seen


def plan(old, new):
    files = {p.stem: p for p in (new / 'submission').glob('*.lean')}
    deps = {}
    changed = set()
    for name, path in files.items():
        before = old / 'submission' / path.name
        if not before.exists() or before.read_bytes() != path.read_bytes():
            changed.add(name)
        imports = re.findall(r'^[ \t]*(?:public +)?import +(\w+)', path.read_text(), re.M)
        deps[name] = set(imports) & files.keys()
    needed = closure(ROOTS, deps)
    reverse = {name: set() for name in files}
    for name, imports in deps.items():
        for dep in imports:
            reverse[dep].add(name)
    affected = closure(changed, reverse)
    if not changed or not needed - affected:
        raise ValueError('expected an incremental build with unchanged dependencies')
    order = graphlib.TopologicalSorter({n: deps[n] for n in needed}).static_order()
    cached = {}
    for name in needed:
        artifact = LIB / (name + '.olean')
        if (new / artifact).is_file():
            cached[name] = new / artifact
        elif name not in affected:
            # Cross-check the old Lake transitive import list independently.
            setup = old / '.lake/build/ir' / (name + '.setup.json')
            imports = json.loads(setup.read_text())['importArts']
            if changed.intersection(imports):
                raise ValueError(f'{name} imports changed modules through the old cache')
            cached[name] = (old / artifact).resolve(strict=True)
    if not any(path.is_relative_to(new) for path in cached.values()):
        raise ValueError('missing bit-packed cache')
    digest = hashlib.sha256()
    for name in sorted(needed):
        digest.update(files[name].read_bytes())
    return order, needed, cached, digest.hexdigest()


def run(args):
    old, new, out = (p.resolve() for p in (args.whole, args.bits, args.output))
    if (old / 'lean-toolchain').read_bytes() != (new / 'lean-toolchain').read_bytes():
        raise ValueError('toolchain mismatch')
    order, needed, cached, digest = plan(old, new)
    out.mkdir(exist_ok=True)
    stamp = out / 'source.sha256'
    if stamp.exists():
        if stamp.read_text() != digest:
            raise ValueError('cache belongs to a different source tree')
    elif any(out.iterdir()):
        raise ValueError('unidentified output directory')
    else:
        stamp.write_text(digest)
    env = dict(os.environ, LEAN_PATH=str(out) + os.pathsep + os.environ['LEAN_PATH'])
    command = [*args.lean, '-j1', '-s131072']
    built = 0
    for name in order:
        dest = out / (name + '.olean')
        if name in cached:
            if not dest.is_symlink() and not dest.exists():
                dest.symlink_to(cached[name])
            if not dest.samefile(cached[name]):
                raise ValueError(f'unexpected dependency for {name}')
        elif dest.is_symlink():
            raise ValueError(f'cannot reuse an old dependency for {name}')
        elif not dest.is_file():
            if args.check_only:
                raise ValueError(f'missing affected dependency {name}')
            tmp = dest.with_suffix('.partial.olean')
            subprocess.run([*command, name + '.lean', '-o', tmp],
                           cwd=new / 'submission', env=env, check=True)
            tmp.replace(dest)
            built += 1
    print(f'{len(needed)} modules, {len(cached)} from Lake caches, {built} rebuilt', flush=True)
    test = Path(__file__).with_name('CheckBitIntegration.lean').resolve()
    subprocess.run([*command, test.name], cwd=test.parent, env=env, check=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check-only', action='store_true', help='require all affected modules to exist')
    for key in ('whole', 'bits', 'output'):
        parser.add_argument(key, type=Path)
    parser.add_argument('lean', nargs='+', help='Lean executable, optionally preceded by its loader')
    run(parser.parse_args())

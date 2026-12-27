"""Plan the local signed-verifier timing build against the original column cache.

The cached runner built all the local modules in one package. Reuse an object
only if its entire local source closure is unchanged. The command stages
changed Lean modules only, and never invokes the challenge or release builder.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import subprocess


def closure(src, tree, cache):
    files = {p.stem: p for p in src.glob('*.lean')}
    deps = {}
    changed = {}

    def visit(name):
        if name in changed:
            return changed[name]
        entry = files[name]
        imports = re.findall(r'^\s*(?:public +)?import +(\w+)', entry.read_text(), re.M)
        deps[name] = [dep for dep in imports if dep in files]
        affected = [visit(dep) for dep in deps[name]]
        old = tree / 'submission' / entry.name
        changed[name] = any(affected) or not old.exists() or old.read_bytes() != entry.read_bytes()
        return changed[name]

    visit('PrivateDispatch')
    reuse = [m for m in changed if not changed[m]]
    rebuild = [m for m in changed if changed[m]]
    if not reuse or 'PackedBundle0323' not in rebuild:
        raise ValueError('incompatible column cache or dependency layout')
    objects = []
    for m in reuse:
        obj = cache / 'obj' / f'{m}.c.o'
        olean = tree / '.lake/build/lib/lean' / f'{m}.olean'
        if not obj.is_file() or not olean.is_file():
            raise FileNotFoundError(f'missing native or Lean cache for {m}')
        objects.append(obj)
    symbols = subprocess.check_output(['nm', '-g', '--defined-only', *objects], text=True)
    inits = set(re.findall(r' T initialize_rfentry_(\w+)$', symbols, re.M))
    if inits != set(reuse):
        raise ValueError(f'wrong cached initializers: {sorted(inits ^ set(reuse))}')
    return reuse, rebuild


def stage(src, tree, cache, out):
    reuse, rebuild = closure(src, tree, cache)
    # The archived directory also contains an instrumented object unrelated
    # to this closure. Pin the audited inputs, independent of absolute paths.
    digest = sha256()
    for m in sorted(reuse):
        for p in (tree / 'submission' / f'{m}.lean',
                  tree / '.lake/build/lib/lean' / f'{m}.olean',
                  cache / 'obj' / f'{m}.c.o'):
            digest.update(p.name.encode() + b'\0' + sha256(p.read_bytes()).digest())
    if digest.hexdigest() != 'de1d5b7b1b90a0987a1e84b6761ea1e6bed81ce63e4ac4661ca24762dc848e2c':
        raise ValueError('reused objects do not match the audited column cache')
    out.mkdir()
    (out / 'lean').mkdir()
    (out / 'obj').mkdir()
    (out / 'logs').mkdir()
    for name, modules in [('reuse', reuse), ('recheck', rebuild)]:
        (out / name).write_text(''.join(f'{m}\n' for m in modules))
    for m in rebuild:
        p = src / f'{m}.lean'
        body = p.read_bytes()
        if m in ('PackedBundle0320', 'PackedDigest'):
            # Both local instances support cardinality proofs. Eager native
            # enumeration would allocate a list of 2^64 words.
            inst = b'local instance : Fintype Word := Fintype.ofEquiv _ wordEquiv.symm'
            if body.count(inst) != 1:
                raise ValueError(f'unexpected Word instance in {m}')
            body = body.replace(inst, b'noncomputable ' + inst)
        if m == 'CheckedMatrix':
            # The correctness theorem quantifies over the specification
            # matrix. Its recursive list constructor overflows the native
            # stack. The live verifier computes checkedData separately.
            spec = b'def baseEntries := substitute Packed674.Compact.columns (entsE program liveLay)'
            if body.count(spec) != 1:
                raise ValueError('unexpected specification matrix')
            body = body.replace(spec, b'noncomputable ' + spec)
        if m == 'PackedBundle0323':
            # In a per-module build the compiler tries to enumerate this proof-only
            # set at startup. Keep its exact value and all theorems about it.
            key = b'def keys : Finset ByteArray :='
            if body.count(key) != 1 or b'noncomputable section\n' + key not in body:
                raise ValueError('unexpected PackedTable.keys definition')
            body = body.replace(key, b'noncomputable ' + key)
        (out / 'lean' / p.name).write_bytes(body)
    with (out / 'objects.sha256').open('w') as f:
        for m in reuse:
            obj = cache / 'obj' / f'{m}.c.o'
            print(sha256(obj.read_bytes()).hexdigest(), obj.resolve(), sep='  ', file=f)
    print(f'{len(reuse)} cached objects, {len(rebuild)} changed modules or dependents')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('src', 'tree', 'cache', 'out'):
        parser.add_argument(name, type=Path)
    stage(**vars(parser.parse_args()))

"""Materialize the Lean part of the 14/11/9 entry in a new directory."""
import argparse
import base64
import ctypes
from graphlib import TopologicalSorter
from pathlib import Path
import re
import shutil

HERE = Path(__file__).resolve().parent
IMPORT = re.compile(r"^import[ \t]+([\w.]+)[ \t]*$", re.M)


def compressed_source(path, library):
    lib = ctypes.CDLL(str(library))
    parts = re.findall(r'"([A-Za-z0-9_-]+)"', path.read_text())
    keys = ('packed', 'release', 'first', 'second')
    lines = ['import CompactData76', 'namespace Trial.Entry.DynamicMatrix',
             'def staticSetup (data : String × String × String × String) : Option Child.Shape.Setup := do']
    encoded = []
    fields = ('1', '2.1', '2.2.1', '2.2.2')
    for name, field, value in zip(keys, fields, parts, strict=True):
        data = value.encode()
        buf = ctypes.create_string_buffer(lib.LZ4_compressBound(len(data)))
        size = lib.LZ4_compress_HC(data, buf, len(data), len(buf), 12)
        if size <= 0:
            raise ValueError(f'compression failed for {name}')
        enc = base64.urlsafe_b64encode(buf.raw[:size]).decode().rstrip('=')
        encoded.append(f'"{enc}"')
        lines.append(f'  let {name} ← Compact.unpackData data.{field} {len(data)}')
    lines.extend(['  Compact.setup packed release first second',
                  'def staticInput : String × String × String × String :=',
                  '  (' + ', '.join(encoded) + ')',
                  'end Trial.Entry.DynamicMatrix', ''])
    return '\n'.join(lines)


def strip_comments(source):
    """Preserve strings and indentation. The input is the fixed source family."""
    pos = start = 0
    pieces = []
    marker = re.compile(r'/-|--|"')
    nested = re.compile(r'/-|-/')
    while match := marker.search(source, pos):
        i = match.start()
        if match[0] == '"':
            pos = i + 1
            while (j := source.find('"', pos)) >= 0:
                if source[j-1] != '\\':
                    break
                pos = j + 1
            if j < 0:
                raise ValueError("unclosed string")
            pos = j + 1
            continue
        pieces.append(source[start:i])
        if match[0] == '--':
            pos = source.find('\n', i)
            if pos < 0:
                pos = len(source)
        else:
            depth = 1
            pos = i + 2
            while depth:
                token = nested.search(source, pos)
                if not token:
                    raise ValueError("unclosed comment")
                depth += 1 if token[0] == '/-' else -1
                pos = token.end()
            pieces.append(' ' if '\n' not in source[i:pos] else '\n')
        start = pos
    pieces.append(source[start:])
    return '\n'.join(line.rstrip() for line in ''.join(pieces).splitlines() if line.strip()) + '\n'


def pack_lean(base, radius, static, output, lz4):
    paths = {f.stem: f for f in base.glob('*.lean')}
    for name in ('SparsePhi', 'SpeedMatrix', 'SpeedLanes4', 'LoweredProjection',
                 'SpeedRows', 'SpeedFront'):
        paths[name] = HERE.parent / 'internal' / f'{name}.lean'
    paths['BitLabels'] = HERE.parent / 'BitLabels.lean'
    paths.update({f.stem: f for f in HERE.glob('*.lean')
                  if not f.stem.startswith('Test')})
    paths.update({f.stem: f for f in radius.glob('*.lean')})
    paths['Solution'] = HERE / 'Solution76.lean.in'
    paths['DynamicMatrix76StaticData'] = static
    text, deps, order = {}, {}, []

    def visit(name):
        if name not in paths or name in text:
            return
        src = (compressed_source(static, lz4) if name == 'DynamicMatrix76StaticData'
               else paths[name].read_text())
        if name == 'RadiusL2Excess':
            # Broader imports in the combined sources make positivity and
            # field_simp recurse through the selection. Use the local bounds.
            src = src.replace(
                '(pow_le_pow_left₀ z0 le _) (by positivity) (by positivity)',
                '(pow_le_pow_left₀ z0 le _) (pow_nonneg z0 _) (Nat.cast_nonneg _)'
            ).replace('rw [← mul_sum,hz]\n      field_simp',
                      "rw [← mul_sum,hz,mul_left_comm,div_mul_cancel₀ _ pz.ne']")
        text[name] = strip_comments(src)
        deps[name] = list(dict.fromkeys(IMPORT.findall(text[name])))
        for dep in sorted(deps[name]):
            visit(dep)
        order.append(name)

    visit('Solution')
    fixed = {'Sponge76Tower', 'Sponge76Windows', 'Sponge76Residual', 'RadiusAlgebra', 'Solution', 'PublicInput76', 'RadiusRepeat', 'PublicEntry76',
             'Refit76', 'DynamicMatrix76Compact', 'CompactData76'}
    for source in text.values():
        fixed.update(re.findall(r'\bfrom\s+(\w+)\b', source))

    def family(name):
        parent = paths[name].parent
        if name in fixed or parent not in (HERE, radius):
            return None
        if re.search(r'^(?:private |instance |attribute \[(?!local)|open private|local instance )',
                     text[name], re.M):
            return None
        return parent

    # Only combine adjacent related modules in dependency order. A section
    # restores options and local notation at every original module boundary.
    groups = []
    for name in order:
        if groups and family(name) and name != 'RadiusL2Excess':
            group = groups[-1]
            prev = group[-1]
            if (family(name) == family(prev) and len(group) < 8 and
                    (prev in deps[name] or name[:7] == prev[:7]) and
                    sum(len(text[n].encode()) for n in group+[name]) < (82000 if group[0] == "Sponge76Route" else 60000)):
                group.append(name)
                continue
        groups.append([name])
    owners = {name: group[0] for group in groups for name in group}
    modules, graph = {}, {}
    for group in groups:
        root = group[0]
        imports = list(dict.fromkeys(owners.get(d, d) for n in group for d in deps[n] if d not in group))
        graph[root] = [d for d in imports if d in text]
        if len(group) == 1 and imports == deps[root]:
            modules[root] = text[root]
            continue
        src = ''.join(f'import {d}\n' for d in imports)
        for name in group:
            body = IMPORT.sub('', text[name]).lstrip('\n')
            src += f'section\n{body}end\n' if len(group) > 1 else body
        modules[root] = src
    list(TopologicalSorter(graph).static_order())
    size = sum(len(s.encode()) for s in modules.values())
    print(f'{len(order)} modules grouped into {len(groups)} files, {size} bytes')
    if size > 33554432 or len(groups) > 1024:
        raise ValueError('Lean source limits exceeded')
    output.mkdir()
    shutil.copyfile(HERE / 'claim76.json', output / 'claim.json')
    lean = output / 'lean'
    lean.mkdir()
    for name, src in modules.items():
        (lean / f'{name}.lean').write_text(src)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ('base', 'radius', 'static', 'output', 'lz4'):
        parser.add_argument('--' + key, required=True, type=lambda s: Path(s).resolve())
    pack_lean(**vars(parser.parse_args()))

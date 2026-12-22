"""Assemble a fresh, cap-checked entry in .lake/674work. Never edit the scored tree.

Use --release for the complete optimized candidate. By default, stage CheckReuse
as a diagnostic import/check module. Use --candidate
for PackedCertified and its rendered Solution, --candidate-check for the same
submission without the theorem, or --solution PATH for a custom entry point.
"""
import argparse
from graphlib import TopologicalSorter
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import tomllib

HERE = Path(__file__).resolve().parent
WORK = Path('.lake/674work')
IMPORT = re.compile(r"^import[ \t]+([\w'.]+)([^\n]*)$", re.M)
PRIVATE = re.compile(r"^open private\b[^\n]*?\bfrom\s+([\w'.]+)", re.M)
CLAIM = WORK/'submissions/final/claim.json'


def packed_solution(work, check_only):
    """Render the official claim and fill its two slots for the packed terminal."""
    out = work/'Solution.lean'
    subprocess.run(['python3', '-I', 'harness/render-challenge.py',
                    'harness/challenge/Challenge.lean.in', CLAIM, out], check=True)
    text = out.read_text()
    imports = 'PackedExtCandidate' if check_only else 'PackedCertified'
    name = 'Packed674.Machine'
    proof = f'{name}.packedCertificate'
    binder = ''
    if check_only:
        # A check of the actual submission and the certificate interface only.
        # Deliberately omit the required certified declaration in this mode.
        binder = f' (h : CertificateR Lvm6.XB.declared6B ({name}.candidate {name}.packedProgram))'
        proof = 'h'
    theorem = 'checkCertificateInterface' if check_only else 'certified'
    changes = {
        'import RecursionFast.Contract': f'import RecursionFast.Contract\nimport {imports}',
        'def submission : Submission := sorry':
            f'def submission : Submission := {name}.candidate {name}.packedProgram',
        'theorem certified : CertificateR declared submission := sorry':
            f'theorem {theorem}{binder} : CertificateR declared submission := by\n'
            f'  have eq : declared = Lvm6.XB.declared6B := rfl\n  rw [eq]\n  exact {proof}',
    }
    for before, after in changes.items():
        if text.count(before) != 1:
            raise ValueError(f'Unexpected challenge template at {before!r}')
        text = text.replace(before, after)
    out.write_text(text)
    return out


def sources(solution):
    paths = {}
    for folder, pattern in [(WORK/'fast120', '*.lean'), (WORK/'reuse', 'Packed*.lean'),
                            (HERE, '*.lean'), (HERE/'overlay', '*.lean')]:
        for p in sorted(folder.glob(pattern)):
            paths[p.stem] = p
    if solution is not None:
        paths['Solution'] = solution
    return paths


def collect(paths, root):
    bodies, imports, graph = {}, {}, {}
    pinned = set()

    def visit(m):
        if m in bodies:
            return
        text = paths[m].read_text()
        bodies[m] = text
        names = []
        for match in IMPORT.finditer(text):
            name, rest = match.groups()
            if rest.strip() and not rest.lstrip().startswith(('--', '/-')):
                raise ValueError(f'Unsupported import in {m}: {match.group(0)}')
            if name.startswith('Packed') and name not in paths:
                raise ValueError(f'Unresolved packed module {name} in {m}')
            names.append(name)
        imports[m] = names
        pinned.update(PRIVATE.findall(text))
        # Isolate private declarations to avoid changing their internal names
        # and to keep repeated private helper names in separate modules.
        if re.search(r'^(?:@\[[^\n]*\]\s+)?private\s+', text, re.M):
            pinned.add(m)
        graph[m] = sorted(set(names).intersection(paths))
        for dep in graph[m]:
            visit(dep)

    visit(root)
    order = list(TopologicalSorter(graph).static_order())
    # Only move base modules that cannot transitively import a packed module.
    derived = set()
    for m in order:
        if m.startswith('Packed') or any(j in derived for j in graph[m]):
            derived.add(m)
    order.sort(key=lambda m: m in derived)
    return order, bodies, imports, pinned


def group(order, pinned, root, chunk):
    result, batch = {}, []
    def flush():
        if batch:
            name = f'PackedBundle{1 + len(result):04}'
            if name in order:
                raise ValueError(f'Bundle name collision: {name}')
            result[name] = batch.copy()
            batch.clear()
    for m in order:
        if m == root or not m.startswith('Packed') or m in pinned:
            flush()
            name = 'Solution' if m == root else m
            if name in result:
                raise ValueError(f'Duplicate output module {name}')
            result[name] = [m]
        else:
            batch.append(m)
            if len(batch) == chunk:
                flush()
    flush()
    return result


def emit(groups, imports, bodies, lean):
    owner = {m: name for name, members in groups.items() for m in members}
    graph = {}
    for name, members in groups.items():
        required = {}
        for m in members:
            for dep in imports[m]:
                dst = owner.get(dep, dep)
                if dst != name:
                    required[dst] = None
        graph[name] = [x for x in required if x in groups]
        if len(members) == 1 and not name.startswith('PackedBundle'):
            # Preserve the #674 text and custom Solution except for renamed imports.
            emitted = set()
            def redirect(match):
                dep = match[1]
                target = owner.get(dep,dep)
                if target in emitted:
                    return match[2]
                emitted.add(target)
                return match[0].replace(dep, target, 1)
            text = IMPORT.sub(redirect, bodies[members[0]])
        else:
            parts = [f'import {dep}\n' for dep in required]
            for m in members:
                # Some vendored files implicitly close an unnamed section at EOF.
                body = IMPORT.sub('', bodies[m])
                openings = len(re.findall(r'^(?:noncomputable )?section[ \t]*(?:--.*)?$', body, re.M))
                endings = len(re.findall(r'^end[ \t]*(?:--.*)?$', body, re.M))
                body += '\nend' * max(0, openings - endings)
                parts += [f'\nsection Scope{m}\n', body,
                          f'\nend Scope{m}\n']
            text = ''.join(parts)
        (lean/(name+'.lean')).write_text(text)
    list(TopologicalSorter(graph).static_order())
    return graph


def check(entry):
    limits = tomllib.loads(Path('harness/season.toml').read_text())['entry']
    files = [p for p in entry.rglob('*') if p.is_file()]
    sizes = {p: p.stat().st_size for p in files}
    counts = dict(files=len(files), bytes=sum(sizes.values()), file_bytes=max(sizes.values()),
                  claim_bytes=sizes[entry/'claim.json'])
    for sub in ('lean','prover'):
        selected = [n for p,n in sizes.items() if p.parent == entry/sub]
        counts[sub+'_files'] = len(selected)
        counts[sub+'_bytes'] = sum(selected)
    for k,n in counts.items():
        print(f'{k} {n:,} / {limits[k]:,}')
    if set(counts) != set(limits):
        raise ValueError(f'Entry metrics differ from season file: {set(counts)^set(limits)}')
    if any(n > limits[k] for k,n in counts.items()):
        raise ValueError('Entry exceeds at least one season cap')
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--solution',type=Path)
    mode.add_argument('--release',action='store_true',
                      help='assemble the optimized 456-module candidate with the full certificate')
    mode.add_argument('--candidate',action='store_true',help='render the packed submission and certificate')
    mode.add_argument('--candidate-check',action='store_true',help='diagnostic submission without a certificate')
    parser.add_argument('--fast-kernel',action='store_true',
                        help='apply the kernel replay optimizations to fresh copies')
    parser.add_argument('--narrow-imports',action='store_true',
                        help='replace broad tactic imports in inherited affine lemmas')
    parser.add_argument('--basic-chart',action='store_true',
                        help='use the narrowed imports and define the affine chart with RatFunc.Basic')
    parser.add_argument('--light-imports',action='store_true',
                        help='use the narrowed imports and elementary replacements for heavy libraries')
    parser.add_argument('--prune', action='store_true',
                        help='omit obsolete proof branches after fixing module boundaries')
    parser.add_argument('--trim-legacy', action='store_true',
                        help='drop the superseded terminal certificate and build the RS lemmas earlier')
    parser.add_argument('--fast-stream', action='store_true',
                        help='factor the 17-term circular sums in the verifier')
    parser.add_argument('--cache-inverses',action='store_true',
                        help='tabulate normalized additive basis inverses in the verifier')
    parser.add_argument('--cluster',action='store_true',
                        help='bundle small inherited modules as well as packed proofs')
    parser.add_argument('--chunk',type=int,default=5)
    parser.add_argument('--prover',type=Path,default=WORK/'native-agent/release/prover')
    args = parser.parse_args()
    if args.release:
        args.candidate = args.fast_kernel = args.light_imports = True
        args.cluster = args.cache_inverses = args.fast_stream = args.trim_legacy = True
        args.prune = True
    if args.chunk < 1:
        parser.error('--chunk must be positive')
    work = Path(tempfile.mkdtemp(dir=WORK, prefix='entry-'))
    print(f'stage {work}', flush=True)
    if args.candidate or args.candidate_check:
        args.solution = packed_solution(work, args.candidate_check)
    root = 'Solution' if args.solution else 'CheckReuse'
    paths = sources(args.solution)
    for directory, enabled in [('replay', args.fast_kernel), ('narrow', args.narrow_imports or args.light_imports or args.basic_chart),
                               ('light', args.light_imports or args.basic_chart), ('cluster-patches', args.cluster),
                               ('inverses', args.cache_inverses), ('speed', args.fast_stream)]:
        if not enabled:
            continue
        for patch in sorted((HERE / directory).glob('*.patch')):
            name = patch.stem
            if directory == 'light' and not args.light_imports and name != 'Lvm6AffChart':
                continue
            output = work / directory / (name + '.lean')
            output.parent.mkdir(exist_ok=True)
            subprocess.run(['patch', '--quiet', '--batch', '--forward', '--fuzz=0',
                            '-o', output, paths[name], '-i', patch], check=True)
            paths[name] = output
    order, bodies, imports, pinned = collect(paths,root)
    if args.cluster:
        from cluster import groups_for_build
        groups = groups_for_build(order,bodies,imports,pinned,root)
    else:
        groups = group(order,pinned,root,args.chunk)
    if args.prune:
        args.trim_legacy = True
        for directory in ('prune-jb', 'prune-phi', 'prune-bip', 'prune-bands'):
            patches = sorted((HERE / directory).glob('*.patch'))
            if not patches:
                raise ValueError(f'Missing patches in {directory}')
            for patch in patches:
                name = patch.stem
                output = work / directory / (name + '.lean')
                output.parent.mkdir(exist_ok=True)
                subprocess.run(['patch', '--quiet', '--batch', '--forward', '--fuzz=0',
                                '-o', output, paths[name], '-i', patch], check=True)
                paths[name] = output
    if args.trim_legacy:
        # Keep the already checked module boundaries while narrowing three imports.
        # The old terminal theorem is independent of the packed certificate.
        assert groups.pop('CombinedCert') == ['CombinedCert']
        replacements = {
            'PackedDomainLog': ['CombinedBudget'],
            'PackedRecovery': ['PackedInner'],
            'PackedRS': ['Lvm6Aff', 'Mathlib.Tactic.LinearCombination', 'Mathlib.Tactic.FieldSimp',
                         'Mathlib.LinearAlgebra.FiniteDimensional.Lemmas', 'Mathlib.LinearAlgebra.Lagrange',
                         'Mathlib.Algebra.MvPolynomial.SchwartzZippel'],
        }
        for name, deps in replacements.items():
            src = bodies[name]
            assert src.startswith('import CombinedCert\n')
            output = work / (name + '.lean')
            output.write_text(''.join(f'import {dep}\n' for dep in deps) + src.split('\n', 1)[1])
            paths[name] = output
        order, bodies, imports, pinned = collect(paths, root)
        if set(order) != {m for members in groups.values() for m in members}:
            raise ValueError('Unexpected legacy dependency closure')
    entry = work/'entry'
    (entry/'lean').mkdir(parents=True)
    (entry/'prover').mkdir()
    graph = emit(groups,imports,bodies,entry/'lean')
    assembly = sorted(args.prover.glob('*.s'))
    expected = {'dispatch','qblob','qblob_leaf','pack','portable','prover-v2','prover-v4','prover-v4p'}
    if {p.stem for p in assembly} != expected:
        raise ValueError(f'Missing or unexpected assembly files in {args.prover}')
    for p in assembly:
        shutil.copyfile(p, entry/'prover'/p.name)
    shutil.copyfile(CLAIM,entry/'claim.json')
    print(f'{root}: {len(order)} modules → {len(groups)} files, '
          f'{sum(m.startswith("PackedBundle") for m in groups)} packed bundles')
    diagnostic = args.solution is None or args.candidate_check
    if diagnostic:
        print('DIAGNOSTIC ONLY: no certificate.')
    counts = check(entry)
    manifest = dict(diagnostic=diagnostic, root=root, groups=groups,
                    dependencies=graph, pinned=sorted(pinned.intersection(order)), counts=counts,
                    entry_sha256={str(p.relative_to(entry)):sha256(p.read_bytes()).hexdigest()
                                  for p in sorted(entry.rglob('*')) if p.is_file()},
                    sources={m:dict(path=str(paths[m]),sha256=sha256(bodies[m].encode()).hexdigest())
                             for m in order})
    (work/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')

if __name__ == '__main__':
    main()

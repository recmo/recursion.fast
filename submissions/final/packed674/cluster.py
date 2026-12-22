"""Combine small adjacent Lean modules while preserving import order and private names."""


def groups_for_build(order, bodies, imports, pinned, root, limit=120000):
    deps = {m: set(imports[m]).intersection(bodies) for m in order}
    depths, domains, owners, bins = {}, {}, {}, []
    sizes, private, histories = [], [], []
    for m in order:
        ds = deps[m]
        depths[m] = 1 + max((depths[x] for x in ds), default=0)
        domains[m] = set(imports[m]) - ds
        for x in ds:
            domains[m].update(domains[x])
        size = len(bodies[m].encode())
        floor = max((owners[x] for x in ds), default=0)
        options = []
        if m not in pinned and m != root:
            for i in range(max(floor, len(bins) - 30), len(bins)):
                if private[i] or sizes[i] + size > limit or len(bins[i]) >= 18:
                    continue
                if m.startswith('Packed') != bins[i][0].startswith('Packed'):
                    continue
                if depths[m] - depths[bins[i][0]] > 6:
                    continue
                # A module can only import earlier bins. Prefer dependency chains,
                # then modules with similar library imports and names.
                distance = len(histories[i] ^ domains[m]) / max(1, len(histories[i] | domains[m]))
                if distance > 0.6 and domains[m] | histories[i] and not ds.intersection(bins[i]):
                    continue
                score = (4 * bool(ds.intersection(bins[i])) + (m[:5] == bins[i][0][:5])
                         + sizes[i] / limit - 2 * distance)
                options.append((score, i))
        if options:
            i = max(options)[1]
        else:
            i = len(bins)
            bins.append([])
            sizes.append(0)
            private.append(m in pinned or m == root)
            histories.append(set())
        bins[i].append(m)
        sizes[i] += size
        histories[i].update(domains[m])
        owners[m] = i
    # These modules export overlapping unqualified names (dot, sumE,
    # prodE). Preserve their visibility throughout each dependency closure.
    anchors = {'LvmVCore', 'LvmDecideBase', 'LvmLoopIR', 'LvmSpineInstance', 'LvmXDecIR4', 'Lvm6FDIR', 'Lvm6KS6'}
    visibility = {}
    for m in order:
        visibility[m] = frozenset({m} & anchors).union(*(visibility[x] for x in deps[m]))
    result = {}
    for i, members in enumerate(bins, 1):
        split = {}
        for m in members:
            split.setdefault(visibility[m], []).append(m)
        for k, part in enumerate(split.values()):
            name = part[0] if len(part) == 1 else f'PackedBundle{i:04}' + (f'Part{k}' if k else '')
            result[name] = part
    return result

"""Six vertex colours: four shared edge colours, and three auxiliary matchings."""

from itertools import combinations

from shore_coloring import forest_coloring
from bipartite_fan import EdgePainting, edge


def fixed_lists(n, edges, lists):
    """Exact finite domain search on the specified edges, with reversible star masks."""
    if not edges:
        return []
    used = [0] * n
    masks = [sum(1 << c for c in options) for options in lists]
    colours = [-1] * len(edges)
    pending = set(range(len(edges)))
    stack = []
    descend = True
    while True:
        if descend:
            if not pending:
                return colours

            def available(i):
                u, v = edges[i]
                return masks[i] & ~(used[u] | used[v])

            i = min(pending, key=lambda j: (bin(available(j)).count("1"), j))
            stack.append([i, available(i)])
            pending.remove(i)
        i, opts = stack[-1]
        u, v = edges[i]
        if colours[i] >= 0:
            old = 1 << colours[i]
            used[u] ^= old
            used[v] ^= old
            colours[i] = -1
        if not opts:
            pending.add(i)
            stack.pop()
            if not stack:
                return None
            descend = False
            continue
        bit = opts & -opts
        stack[-1][1] ^= bit
        used[u] |= bit
        used[v] |= bit
        colours[i] = bit.bit_length() - 1
        descend = True


def four_classes(n, edges, parts):
    labels = {v: j for j, part in enumerate(parts) for v in part}
    assert (
        len(parts) == 6 and set(labels) == set(range(n)) and sum(map(len, parts)) == n
    )
    assert all(labels[u] != labels[v] for u, v in edges)
    deg = [sum(v in e for e in edges) for v in range(n)]
    d = max(deg)
    assert d >= 3
    g = EdgePainting(n, d + 1)
    ids = [g.insert(u, v) for u, v in edges]
    base = [g.colors[i] for i in ids]
    # A single successfully completed choice is a sufficient certificate.
    for attempt, four in enumerate(combinations(range(d + 1), 4), 1):
        selected = [i for i, c in enumerate(base) if c in four]
        remaining = [edges[i] for i in selected]
        options = [set(range(6)) - {labels[u], labels[v]} for u, v in remaining]
        low = fixed_lists(n, remaining, options)
        if low is None:
            continue
        high = {c: i for i, c in enumerate(sorted(set(range(d + 1)) - set(four)), 6)}
        colours = [high.get(c) for c in base]
        for i, c in zip(selected, low):
            colours[i] = c
        return [labels[v] for v in range(n)] + colours, dict(
            d=d,
            residual_edges=len(low),
            selected=list(four),
            attempts=attempt,
            residual_degree=max(
                (sum(v in e for e in remaining) for v in range(n)), default=0
            ),
        )
    return None, {"d": d}


def three_matchings(n, edges, parts, ms):
    """Each ordinary component receives one dummy; only its saturated vertices matter."""
    protected = set().union(*parts[:3])
    H = set(range(n)) - protected
    assert (
        len(parts) == 6
        and set().union(*parts) == set(range(n))
        and sum(map(len, parts)) == n
    )
    labels = {v: i for i, p in enumerate(parts) for v in p}
    assert all(labels[u] != labels[v] for u, v in edges)
    assert len(ms) == 3 and sum(map(len, ms)) == len(set().union(*ms))
    for p, m in zip(parts, ms):
        ends = [v for e in m for v in e]
        assert len(set(ends)) == len(ends) and not (set(ends) & p) and m <= set(edges)
    d = max(sum(v in e for e in edges) for v in range(n))
    special = {e: d + i for i, m in enumerate(ms) for e in m}
    physical = [e for e in edges if e not in special]
    deg = [sum(v in e for e in physical) for v in range(n)]
    if any(deg[v] + (v in H) > d for v in range(n)):
        return None
    adj = {v: set() for v in H}
    for u, v in edges:
        if u in H and v in H:
            adj[u].add(v)
            adj[v].add(u)
    markers = {}
    available = set(H)
    nodes = n
    while available:
        root = min(available)
        todo = [root]
        available.remove(root)
        block = []
        while todo:
            v = todo.pop()
            block.append(v)
            for w in sorted(adj[v] & available):
                available.remove(w)
                todo.append(w)
        if len(block) > d:
            return None
        for v in block:
            markers[v] = (v, nodes)
        nodes += 1
    aug = physical + list(markers.values())
    # Check Fournier's hypothesis on the whole augmented graph, including the dummies.
    aug_degree = [0] * nodes
    for u, v in aug:
        aug_degree[u] += 1
        aug_degree[v] += 1
    full = {v for v in range(nodes) if aug_degree[v] == d}
    parent = {v: v for v in full}

    def root(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    for u, v in aug:
        if u in full and v in full:
            a, b = root(u), root(v)
            if a == b:
                return None
            parent[a] = b
    colouring, _ = forest_coloring(nodes, aug, d)
    points = {v: d + labels[v] for v in protected}
    points.update({v: colouring[e] for v, e in markers.items()})
    return [points[v] for v in range(n)] + [
        special[e] if e in special else colouring[e] for e in edges
    ]


def padded_six(t):
    """An odd regular overfull six-partite graph with its six-clique visible at index 0 in each part."""
    assert t >= 4 and t % 2 == 0
    parts = [set(range(i * t, (i + 1) * t)) for i in range(5)] + [
        set(range(5 * t, 6 * t + 1))
    ]
    es = {edge(u, v) for p, q in combinations(parts, 2) for u in p for v in q}
    # Match half of each of the first five classes clockwise, the other half anticlockwise.
    for i in range(5):
        for j in range(t // 2):
            es.remove(edge(i * t + j, ((i + 1) % 5) * t + t // 2 + j))
    return sorted(es), parts


def matching_extension(
    n, edges, parts, exceptional, ordinary, selected_colours, allowance
):
    """An exceptional matching and a hitting set of missing ordinary colours."""
    k = len(parts)
    r = k - allowance
    assert (k, allowance) in ((4, 2), (6, 3), (7, 3))
    labels = {v: j for j, part in enumerate(parts) for v in part}
    assert sum(map(len, parts)) == n and set(labels) == set(range(n))
    assert all(labels[u] != labels[v] for u, v in edges)
    d = max(sum(v in e for e in edges) for v in range(n))
    assert selected_colours <= set(range(d)) and len(selected_colours) == r
    assert exceptional <= set(edges) and set(ordinary) == set(edges) - exceptional
    ends = [v for e in exceptional for v in e]
    assert len(ends) == len(set(ends))
    incident = [set() for _ in range(n)]
    for (u, v), c in ordinary.items():
        assert 0 <= c < d and c not in incident[u] and c not in incident[v]
        incident[u].add(c)
        incident[v].add(c)
    assert all(selected_colours - incident[v] for v in ends)
    selected = [e for e in edges if e in exceptional or ordinary[e] in selected_colours]
    lists = [set(range(k)) - {labels[u], labels[v]} for u, v in selected]
    maxdeg = max(sum(v in e for e in selected) for v in range(n))
    assert maxdeg <= r
    low = fixed_lists(n, selected, lists)
    assert low is not None
    high = {c: i for i, c in enumerate(sorted(set(range(d)) - selected_colours), k)}
    ec = {e: high[c] for e, c in ordinary.items() if c not in selected_colours}
    ec.update(zip(selected, low))
    return [labels[v] for v in range(n)] + [ec[e] for e in edges], dict(
        d=d, rank=r, residual_edges=len(selected), residual_degree=maxdeg
    )


def one_exception(n, edges, parts, exceptional, ordinary, allowance=3):
    d = max(sum(v in e for e in edges) for v in range(n))
    r = len(parts) - allowance
    taken = {
        min(set(range(d)) - {c for e, c in ordinary.items() if w in e})
        for w in exceptional
    }
    taken.update(sorted(set(range(d)) - taken)[: r - len(taken)])
    return matching_extension(
        n, edges, parts, {exceptional}, ordinary, taken, allowance
    )


def subdivided_six(t):
    """One edge of the balanced complete six-partite graph is subdivided."""
    parts = [set(range(i * t, (i + 1) * t)) for i in range(6)]
    circle = list(range(6))
    base = {}
    for round_index in range(5):
        for j in range(3):
            p, q = circle[j], circle[-1 - j]
            for a in range(t):
                for b in range(t):
                    base[edge(p * t + a, q * t + b)] = round_index * t + (b - a) % t
        circle = [circle[0], circle[-1]] + circle[1:-1]
    u, v = 0, t
    c = base.pop((u, v))
    new = 6 * t
    base[u, new] = c
    parts[2].add(new)
    exc = (v, new)
    return new + 1, sorted(set(base) | {exc}), parts, exc, base

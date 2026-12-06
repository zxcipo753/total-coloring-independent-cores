"""Build overlapping-matching examples. All colour indices are zero based."""

from itertools import combinations
import random
from bipartite_fan import EdgePainting, edge, matching


def double_star_blocks(t):
    d = 10 * t
    n = 2 * d + 1
    small = set()
    core = set()
    H = set(range(d, n))
    for s in range(d, d + 6 * t, 6):
        small.update((s, s + 4, s + 5))
        core.update(
            ((s, s + 1), (s, s + 2), (s, s + 3), (s + 1, s + 4), (s + 1, s + 5))
        )
    omitted = [v for v in sorted(H) for e in core if v in e]
    cut = {(a, h) for a in range(d) for h in H if h != omitted[a]}
    return n, sorted(cut | core), [set(range(d)), small, H - small]


def join_to(target, hosts, es):
    graph = {v: set() for v in target}
    for u, v in es:
        if u in graph and v in hosts:
            graph[u].add(v)
        if v in graph and u in hosts:
            graph[v].add(u)
    m = matching(graph, graph)
    assert len(m) == len(graph)
    return m


def witness(name, n, es, parts, mx, my, yellow):
    es = sorted(es)
    A, B, C = map(set, parts)
    live = (B | C) - yellow
    degree = [0] * n
    for u, v in es:
        degree[u] += 1
        degree[v] += 1
    d = max(degree)
    rest = set(es) - mx - my
    core = [
        (u, v) if u in B else (v, u)
        for u, v in sorted(rest)
        if u not in A and v not in A
    ]
    cut = [(u, v) if u in A else (v, u) for u, v in sorted(rest) if u in A or v in A]
    painting = EdgePainting(n, d)
    ids = {edge(u, v): painting.insert(u, v) for u, v in core + cut}
    old = {e: painting.colors[index] for e, index in ids.items()}
    lists = {v: set(range(d)) for v in live}
    neighbors = {v: set() for v in live}
    for (u, v), c in old.items():
        if u in live:
            lists[u].discard(c)
        if v in live:
            lists[v].discard(c)
    for u, v in es:
        if u in live and v in live:
            neighbors[u].add(v)
            neighbors[v].add(u)
    # Find a size-certified ordinary list order, independent of the old edge colours.
    degree_j = degree.copy()
    for u, v in mx | my:
        degree_j[u] -= 1
        degree_j[v] -= 1
    pending = set(live)
    order = []
    while pending:
        removable = [
            v for v in pending if d - degree_j[v] > len(pending & neighbors[v])
        ]
        assert removable, (name, pending)
        v = min(removable)
        pending.remove(v)
        order.append(v)
    pc = {v: d for v in A}
    pc.update({v: d + 1 for v in yellow})
    for v in reversed(order):
        pc[v] = min(lists[v] - {pc[w] for w in neighbors[v] if w in pc})
    ec = dict(old)
    ec.update({e: d for e in mx})
    ec.update({e: d + 1 for e in my})
    return dict(
        name=name,
        n=n,
        d=d,
        parts=[sorted(p) for p in parts],
        edges=es,
        mx=sorted(mx),
        my=sorted(my),
        yellow=sorted(yellow),
        peel=order,
        colors=[pc[v] for v in range(n)] + [ec[e] for e in es],
    )


def double_plan(t, deleted=()):
    n, full_edges, parts = double_star_blocks(t)
    A, B, C = map(set, parts)
    es = set(full_edges) - set(deleted)
    d = 10 * t
    mx, target, ordinary_b = set(), set(range(d + 6 * t, n)), set()
    for s in range(d, d + 6 * t, 6):
        mx.update(((s, s + 2), (s + 1, s + 4)))
        target.update((s + 1, s + 3, s + 5))
        ordinary_b.add(s + 5)
    return n, es, [A, B, C], mx, join_to(target, A, es), B - ordinary_b


def triple():
    n, es, parts, mx, my, yellow = double_plan(2, ((0, 32), (0, 33)))
    P, U, V = parts
    off = lambda s, i: {v + n * i for v in s}
    shift = lambda m, i: {(u + n * i, v + n * i) for u, v in m}
    all_edges = set().union(*(shift(es, i) for i in range(3)))
    all_edges.update(combinations((0, n, 2 * n), 2))
    all_parts = [
        P | off(V, 1) | off(V, 2),
        U | off(P, 1) | off(U, 2),
        V | off(U, 1) | off(P, 2),
    ]
    branch_x = join_to(U, P - {0}, es)
    exposed = P - {v for e in branch_x for v in e}
    branch_y = join_to(exposed, V, es)
    for i in (1, 2):
        mx |= shift(branch_x, i)
        my |= shift(branch_y, i)
        yellow |= off(U, i)
    mx.add((n, 2 * n))
    return witness("123-glued", 3 * n, all_edges, all_parts, mx, my, yellow)


def small_first(r):
    n = 2 * r + 3
    A, B, C = {0, 1}, set(range(2, 2 + r)), set(range(2 + r, n))
    es = {(b, c) for b in B for c in C} | {(a, c) for a in A for c in C}
    es.update(((0, 2), (1, 3)))
    mx = join_to(B, C, es)
    uncovered = C - {v for e in mx for v in e}
    my = join_to(uncovered, A, es)
    return witness("small-A-overfull-" + str(r), n, es, [A, B, C], mx, my, B)


def regular(k, s, seed):
    """Each of three bipartite blocks is a shuffled s-factor of K_(k,k)."""
    rng = random.Random(seed)
    parts = [set(range(i * k, (i + 1) * k)) for i in range(3)]
    es = set()
    for i, j in combinations(range(3), 2):
        left, right = sorted(parts[i]), sorted(parts[j])
        rng.shuffle(left)
        rng.shuffle(right)
        for offset in rng.sample(range(k), s):
            es.update((u, right[(h + offset) % k]) for h, u in enumerate(left))
    A, B, C = parts
    mx = join_to(B, C, es)
    return witness(
        "regular-{}-{}-{}".format(k, s, seed), 3 * k, es, parts, mx, set(), B
    )


def all_witnesses():
    rows = [witness("double-" + str(t), *double_plan(t)) for t in (1, 2, 3, 5)]
    rows.append(triple())
    rows.extend(small_first(r) for r in (2, 3, 12))
    rows.extend(
        regular(k, s, seed)
        for k, s, seed in ((3, 3, 0), (3, 2, 7), (5, 3, 19), (7, 4, 35), (9, 5, 41))
    )
    return rows

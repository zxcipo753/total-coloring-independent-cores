"""Constructive total-colouring tools. All graphs are finite and simple."""

from collections import deque
from itertools import combinations

from bipartite_fan import EdgePainting, bipartition, both_shores, edge, even_points


def graph(n, edges, independent):
    inside = set(range(n)) - set(independent)
    adj = {v: set() for v in inside}
    degrees = [0] * n
    assert set(independent) <= set(range(n)) and len(set(edges)) == len(edges)
    for u, v in edges:
        assert 0 <= u < v < n and (u in inside or v in inside)
        degrees[u] += 1
        degrees[v] += 1
        if u in inside and v in inside:
            adj[u].add(v)
            adj[v].add(u)
    return adj, degrees, max(degrees, default=0)


def paths_and_cycles(adj):
    """Each list is in graph order, including singletons. Iterate paths first."""
    assert all(len(ns) <= 2 for ns in adj.values())
    seen = set()
    for start in sorted(adj, key=lambda v: (len(adj[v]) == 2, v)):
        if start in seen:
            continue
        seq = [start]
        seen.add(start)
        while more := adj[seq[-1]] - seen:
            w = min(more)
            seq.append(w)
            seen.add(w)
        yield seq, len(seq) > 2 and start in adj[seq[-1]]


def maximum_covering_cubics(adj):
    side, _ = bipartition(adj, adj)
    left = {u for u in adj if side[u] == 0}
    cubic = {u for u in adj if len(adj[u]) == 3}
    initial = both_shores(left, set(adj) - left, cubic, adj)
    mate = {v: w for e in initial for v, w in (e, e[::-1])}
    while True:
        roots = sorted(left - mate.keys())
        parent = {u: None for u in roots}
        todo = deque(roots)
        end = None
        while todo and end is None:
            u = todo.popleft()
            for v in sorted(adj[u]):
                if mate.get(u) == v:
                    continue
                if v not in mate:
                    end = (u, v)
                    break
                w = mate[v]
                if w not in parent:
                    parent[w] = (u, v)
                    todo.append(w)
        if end is None:
            break
        while end is not None:
            u, v = end
            mate[u], mate[v] = v, u
            end = parent[u]
    assert cubic <= mate.keys()
    return {edge(v, w) for v, w in mate.items()}


def small_total(n, edges, palette_size):
    """Complete iterative list search used only for the classical small-degree base."""
    stars = [[] for _ in range(n)]
    neighbours = [set() for _ in range(n + len(edges))]
    for i, (u, v) in enumerate(edges, n):
        neighbours[u].add(v)
        neighbours[v].add(u)
        stars[u].append(i)
        stars[v].append(i)
    for v, star in enumerate(stars):
        for i, j in combinations([v] + star, 2):
            neighbours[i].add(j)
            neighbours[j].add(i)
    palette = (1 << palette_size) - 1
    domains = [palette] * len(neighbours)
    colours = [-1] * len(domains)
    free = set(range(len(domains)))
    stack = []
    descend = True
    while True:
        if descend:
            if not free:
                return colours
            v = min(
                free, key=lambda w: (bin(domains[w]).count("1"), -len(neighbours[w]), w)
            )
            opts = domains[v]
            # Previously unused colour names are interchangeable.
            used = {c for c in colours if c >= 0}
            fresh = next(
                (i for i in range(palette_size) if i not in used), palette_size
            )
            opts &= (1 << (fresh + 1)) - 1
            free.remove(v)
            stack.append([v, opts, []])
        v, opts, undo = stack[-1]
        for w, old in undo:
            domains[w] = old
        undo.clear()
        colours[v] = -1
        if not opts:
            stack.pop()
            free.add(v)
            if not stack:
                raise ValueError("no total colouring in the specified palette")
            descend = False
            continue
        bit = opts & -opts
        stack[-1][1] ^= bit
        colours[v] = bit.bit_length() - 1
        for w in neighbours[v] & free:
            if domains[w] & bit:
                undo.append((w, domains[w]))
                domains[w] ^= bit
        descend = all(domains[w] for w, _ in undo)


def marker_slack(paint, x, y):
    """The only possible parallel spokes from x go to the fan root y."""
    q = len(paint.palette)
    star = paint.stars[x]
    targets = [paint.other(e, x) for e in star.values()]
    parallel = targets.count(y)
    others = [v for v in targets if v != y]
    assert len(others) == len(set(others)) and len(star) < q
    saturated = sum(len(paint.stars[v]) == q for v in others)
    missing = q - len(paint.stars[y])
    return missing, saturated, parallel


def insert_marker(paint, x, y, stats):
    missing, saturated, parallel = marker_slack(paint, x, y)
    assert missing > saturated + parallel, (x, y, missing, saturated, parallel)
    stats["parallel_steps"] += bool(parallel)
    stats["zero_neighbours"] = max(stats["zero_neighbours"], saturated)
    stats["min_margin"] = min(stats["min_margin"], missing - saturated - parallel)
    swaps = paint.swaps
    idx = paint.insert(x, y)
    stats["marker_swaps"] = stats.get("marker_swaps", 0) + paint.swaps - swaps
    return idx


def subcubic(n, edges, independent):
    independent = set(independent)
    adj, _, d = graph(n, edges, independent)
    assert all(len(ns) <= 3 for ns in adj.values())
    q = d + 1
    stats = dict(
        parallel_steps=0,
        zero_neighbours=0,
        min_margin=q,
        degree_two_holes=0,
        max_bucket=0,
        swaps=0,
        small_base=False,
    )
    M = maximum_covering_cubics(adj)
    mate = {v: w for e in M for v, w in (e, e[::-1])}
    residual = {v: ns - {mate.get(v)} for v, ns in adj.items()}
    hole = set(adj) - set(mate)
    assert all(not (adj[v] & hole) for v in hole)
    buckets = {v: n + j for j, e in enumerate(sorted(M)) for v in e}
    residual_lists = {v: ns.copy() for v, ns in residual.items()}
    attachments = {}
    stats["multi_hole_paths"] = 0
    stats["cycles_with_holes"] = 0
    for seq, cycle in paths_and_cycles(residual):
        count = sum(v in hole for v in seq)
        stats["multi_hole_paths"] += not cycle and count >= 2
        stats["cycles_with_holes"] += cycle and count > 0
        for i, v in enumerate(seq):
            if v in hole and (i or cycle):
                pred = seq[i - 1]
                attachments[v] = buckets[pred]
                residual_lists[v].remove(pred)
                residual_lists[pred].remove(v)
    assert len(set(attachments.values())) == len(attachments)
    stats["degree_two_holes"] = sum(len(adj[v]) == 2 for v in hole)
    stats["max_bucket"] = 4 + bool(attachments) if M else 0
    paint = EdgePainting(n + len(M), q)
    physical = {e: paint.insert(*e) for e in edges if e not in M}
    reserved = {}
    # The two endpoints contribute four markers before a hole can contribute a fifth.
    requests = [(v, buckets[v]) for v in sorted(mate) for _ in range(2)] + sorted(
        attachments.items()
    )
    for v, dummy in requests:
        if d < 6:
            free, zero, parallel = marker_slack(paint, v, dummy)
            if free <= zero + parallel:
                stats["small_base"] = True
                return small_total(n, edges, d + 2), stats
        reserved.setdefault(v, []).append(insert_marker(paint, v, dummy, stats))
    options = {v: {paint.colors[i] for i in ids} for v, ids in reserved.items()}
    for v in hole - reserved.keys():
        options[v] = {min(paint.palette - paint.stars[v].keys())}
    points = {v: q for v in independent}
    for seq, cycle in paths_and_cycles(residual_lists):
        singles = [i for i, v in enumerate(seq) if v in hole]
        if cycle:
            assert not singles and not len(seq) % 2
            points.update(even_points(seq, options))
        else:
            assert len(singles) <= 1
            start = singles[0] if singles else 0
            points[seq[start]] = min(options[seq[start]])
            for i in range(start - 1, -1, -1):
                points[seq[i]] = min(options[seq[i]] - {points[seq[i + 1]]})
            for i in range(start + 1, len(seq)):
                points[seq[i]] = min(options[seq[i]] - {points[seq[i - 1]]})
    stats["swaps"] = paint.swaps
    return [points[i] for i in range(n)] + [
        q if e in M else paint.colors[physical[e]] for e in edges
    ], stats


def components(adj):
    left = set(adj)
    while left:
        root = min(left)
        left.remove(root)
        todo, block = [root], []
        while todo:
            v = todo.pop()
            block.append(v)
            for w in sorted(adj[v] & left):
                left.remove(w)
                todo.append(w)
        yield block


def cycle_of(block, adj):
    degree = {v: len(adj[v]) for v in block}
    queue = deque(v for v in block if degree[v] <= 1)
    while queue:
        v = queue.popleft()
        for w in adj[v]:
            degree[w] -= 1
            if degree[w] == 1:
                queue.append(w)
    live = {v for v in block if degree[v] >= 2}
    if not live:
        return []
    seq = [min(live)]
    while len(seq) < len(live):
        seq.append(min((adj[seq[-1]] & live) - set(seq)))
    assert seq[0] in adj[seq[-1]]
    return seq


def pseudoforest(n, edges, independent):
    """Total-colour an independent set plus an arbitrary pseudoforest."""
    A = set(independent)
    adj, deg, d = graph(n, edges, A)
    q = d + 1
    assert all(
        sum(len(adj[v]) for v in block) <= 2 * len(block) for block in components(adj)
    )
    if d <= 3:
        return small_total(n, edges, d + 2), {"base": True}

    # An old A-neighbour, including a migrated one, is excluded from adj[v].
    moved = []
    for v in sorted(adj):
        if len(adj[v]) == deg[v]:
            moved.append(v)
            A.add(v)
            for w in adj.pop(v):
                adj[w].remove(v)
    assert all(len(ns) < deg[v] for v, ns in adj.items())
    inner = {v for v in adj if len(adj[v]) >= 2}
    M, guards = set(), []
    roots = set()
    for block in components(adj):
        cycle = cycle_of(block, adj)
        odd = len(cycle) % 2
        if odd:
            guards.append((cycle[0], cycle[1]))
            roots.add(cycle[0])
        seeds = cycle or [min(block, key=lambda v: (-len(adj[v]), v))]
        for i in range(odd, len(cycle) - 1, 2):
            M.add(edge(cycle[i], cycle[i + 1]))
        taken = {v for e in M for v in e}
        seen = set(seeds)
        todo = deque(seeds)
        while todo:
            v = todo.popleft()
            children = sorted(adj[v] - seen)
            seen.update(children)
            todo.extend(children)
            if children and v not in taken and v not in roots:
                M.add(edge(v, children[0]))
                taken.update((v, children[0]))
    covered = {v for e in M for v in e}
    assert len(covered) == 2 * len(M) and inner - covered == roots

    # The root's marker goes to its neighbour's dummy. Its leaves keep their own dummy.
    groups = {v: n + i for i, v in enumerate(sorted(inner))}
    copies = {v: 1 if v in roots or not adj[v] & inner else 2 for v in inner}
    leaves = {
        v: next(iter(adj[v]))
        for v in set(adj) - inner - covered
        if deg[v] == d and adj[v] & inner
    }
    loads = {v: copies[v] for v in inner}
    for r, s in guards:
        loads[r] -= 1
        loads[s] += 1
    for u in leaves.values():
        loads[u] += 1
    assert all(k <= d for k in loads.values())
    g = EdgePainting(n + len(inner), q)
    physical = {e: g.insert(*e) for e in edges if e not in M}
    stats = dict(parallel_steps=0, zero_neighbours=0, min_margin=q)
    marks = {}
    for r, s in guards:
        marks[r] = [insert_marker(g, r, groups[s], stats)]
        marks[s] = [insert_marker(g, s, groups[s], stats) for _ in range(2)]
    for v in sorted(inner - marks.keys()):
        marks[v] = [g.mark(v, groups[v]) for _ in range(copies[v])]
    for v, u in sorted(leaves.items()):
        marks[v] = [insert_marker(g, v, groups[u], stats)]

    options = {v: {g.colors[i] for i in ids} for v, ids in marks.items()}
    remaining = {v: adj[v] & inner for v in inner}
    for r, s in guards:
        remaining[r].remove(s)
        remaining[s].remove(r)
    points = {v: q for v in A}
    for block in components(remaining):
        cycle = cycle_of(block, remaining)
        if cycle:
            assert len(cycle) % 2 == 0
            points.update(even_points(cycle, options))
        seeds = cycle or [min(block, key=lambda v: (len(options[v]), v))]
        if not cycle:
            points[seeds[0]] = min(options[seeds[0]])
        todo = deque(seeds)
        while todo:
            v = todo.popleft()
            for w in sorted(remaining[v] - points.keys()):
                points[w] = min(options[w] - {points[v]})
                todo.append(w)
    repaired = set()
    for v in sorted(set(adj) - inner):
        opts = options[v] if v in marks else g.palette - g.stars[v].keys()
        free = opts - {points[w] for w in adj[v] if w in points}
        if free:
            points[v] = min(free)
            continue
        # A full leaf and its root are both unmatched. At most one leaf per root
        # can fail because their distinct markers meet at the root's private dummy.
        r = leaves[v]
        assert r in roots - repaired and {v, r}.isdisjoint(covered)
        e = edge(r, v)
        points[v] = g.colors[physical[e]]
        assert points[v] != points[r]
        M.add(e)
        repaired.add(r)
    word = [points[i] for i in range(n)] + [
        q if e in M else g.colors[physical[e]] for e in edges
    ]
    return word, dict(
        guards=guards,
        moved=moved,
        repaired=sorted(repaired),
        fan=stats,
        swaps=g.swaps,
        max_load=max(loads.values(), default=0),
    )

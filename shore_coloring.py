"""Construct total colourings for the two arbitrary-degree results. Standard library."""

from collections import defaultdict, deque
from itertools import combinations
from linear_core import edge, cut_coloring, walk_components, path_points, even_points


def matching(left, adj):
    """Choose a maximum bipartite matching with iterative augmenting paths."""
    occupied = {}
    for root in sorted(left):
        queue = deque([root])
        parent = {root: None}
        endpoint = None
        while queue and endpoint is None:
            u = queue.popleft()
            for v in sorted(adj[u]):
                if v not in occupied:
                    endpoint = u, v
                    break
                w = occupied[v]
                if w not in parent:
                    parent[w] = u, v
                    queue.append(w)
        while endpoint is not None:
            u, v = endpoint
            occupied[v] = u
            endpoint = parent[u]
    return {edge(u, v) for v, u in occupied.items()}


def paint_base(n, d, already, cut):
    """Insert an ordered edge xy at x. At most one current x-neighbour may reach d."""
    stars = [dict() for _ in range(n)]
    palette = set(range(d))
    colors = {}

    def put(u, v, c):
        assert c not in stars[u] and c not in stars[v]
        stars[u][c], stars[v][c] = v, u
        colors[edge(u, v)] = c

    def erase(u, v):
        c = colors.pop(edge(u, v))
        del stars[u][c], stars[v][c]
        return c

    for (u, v), c in already.items():
        put(u, v, c)
    swaps = 0
    for x, y in cut:
        free = palette - stars[x].keys()

        def fan():
            parent = {y: None}
            queue = deque([y])
            while queue:
                site = queue.popleft()
                for c in sorted(palette - stars[site].keys()):
                    if c in free:
                        return parent, (site, c)
                    nxt = stars[x][c]
                    if nxt not in parent:
                        parent[nxt] = site
                        queue.append(nxt)
            return parent, None

        parent, ending = fan()
        if ending is None:
            alpha = min(free)
            # A maximal fan has more missing-colour occurrences than its spokes.
            # Try both terminal components for each repeated missing colour.
            missing = defaultdict(list)
            for site in parent:
                for beta in palette - stars[site].keys():
                    missing[beta].append(site)
            for beta, sites in sorted(missing.items()):
                if len(sites) < 2:
                    continue
                for site in sites:
                    route = []
                    u, c = site, alpha
                    while c in stars[u]:
                        v = stars[u][c]
                        route.append((u, v, c))
                        u, c = v, beta if c == alpha else alpha
                    if u == x:
                        continue
                    assert all(x not in (u, v) for u, v, c in route)
                    for u, v, c in route:
                        erase(u, v)
                    for u, v, c in route:
                        put(u, v, beta if c == alpha else alpha)
                    attempt, ending = fan()
                    if ending is not None:
                        parent = attempt
                        swaps += 1
                        break
                    for u, v, c in route:
                        erase(u, v)
                    for u, v, c in route:
                        put(u, v, c)
                if ending is not None:
                    break
        assert ending is not None
        site, c = ending
        while site != y:
            prev = parent[site]
            old = erase(x, site)
            put(x, site, c)
            site, c = prev, old
        put(x, y, c)
    return colors, swaps


def prepare(n, edges, A):
    A = set(A)
    H = set(range(n)) - A
    adj = {v: set() for v in H}
    cross = defaultdict(set)
    cut = []
    deg = [0] * n
    for u, v in edges:
        assert 0 <= u < v < n and not (u in A and v in A)
        deg[u] += 1
        deg[v] += 1
        if u in H and v in H:
            adj[u].add(v)
            adj[v].add(u)
        else:
            a, h = (u, v) if u in A else (v, u)
            cut.append((a, h))
            cross[h].add(a)
    d = max(deg, default=0)
    isolates = [v for v in H if not adj[v] and deg[v] == d and d > 0]
    N = matching(isolates, cross)
    assert len(N) == len(isolates)
    return A, H, adj, deg, d, N, [(a, h) for a, h in cut if edge(a, h) not in N]


def degree_two(n, edges, A):
    A, H, adj, deg, d, N, cut = prepare(n, edges, A)
    assert all(len(vs) <= 2 for vs in adj.values())
    comps = list(walk_components(H, adj))
    M = {edge(seq[0], seq[-1]): 0 for seq, cycle in comps if cycle and len(seq) % 2}
    ec, swaps = paint_base(n, d, M, cut)
    used = defaultdict(set)
    for (u, v), c in ec.items():
        used[u].add(c)
        used[v].add(c)
    lists = {v: set(range(d)) - used[v] for v in H}
    X, Y = d, d + 1
    point = {a: X for a in A}
    for e in N:
        ec[e] = Y
    for seq, cycle in comps:
        if len(seq) == 1:
            v = seq[0]
            point[v] = min(lists[v]) if lists[v] else Y
            continue
        odd = cycle and len(seq) % 2
        route = seq + [seq[0]] if cycle and not odd else seq
        for j, (u, v) in enumerate(zip(route, route[1:])):
            ec[edge(u, v)] = Y if j % 2 else X
        if odd:
            point[seq[0]] = Y
            point.update(path_points(seq[:0:-1], lists))
        elif cycle:
            point.update(even_points(seq, lists))
        else:
            lists[seq[0]].add(Y)
            if (len(seq) - 1) % 2:
                lists[seq[-1]].add(Y)
            point.update(path_points(seq[::-1], lists))
    return [point[i] for i in range(n)] + [ec[e] for e in edges], swaps


def forced_triangle(d=6):
    # Each A-vertex misses one cut neighbour; two deletions at each triangle vertex.
    assert d == 6
    edges = {(a, h) for a in range(6) for h in range(6, 13) if h != 6 + a // 2}
    edges.update(combinations(range(6, 9), 2))
    return 13, sorted(edges), list(range(6))


def paired_triangle_blocks(t):
    d = 6 * t
    order = 2 * d + 1
    first = {(a, h) for a in range(d) for h in range(d, order) if h != d + a // 2}
    for start in range(d, d + d // 2, 3):
        first.update(combinations(range(start, start + 3), 2))
    first.remove((0, 2 * d))
    edges = (
        first
        | {(order + u, order + v) for u, v in first}
        | {(0, order + 2 * d), (2 * d, order)}
    )
    return 2 * order, sorted(edges), list(range(d)) + list(range(order, order + d))


def double_star_blocks(t):
    d = 10 * t
    H = range(d, 2 * d + 1)
    internal = []
    B = []
    for j in range(t):
        s = d + 6 * j
        internal.extend(
            [(s, s + 1), (s, s + 2), (s, s + 3), (s + 1, s + 4), (s + 1, s + 5)]
        )
        B.extend([s, s + 4, s + 5])
    removed = [v for v in H for e in internal if v in e]
    es = {(a, v) for a in range(d) for v in H if v != removed[a]}
    return (
        2 * d + 1,
        sorted(es | set(internal)),
        [list(range(d)), B, sorted(set(H) - set(B))],
    )


def split_matching_host(d):
    # Subdivide each of d/2 independent edges of K_d,d with the same new apex.
    assert d >= 2 and not d % 2
    B, C = list(range(1, d + 1)), list(range(d + 1, 2 * d + 1))
    edges = {(u, v) for u in B for v in C}
    for i in range(d // 2):
        edges.remove((B[i], C[i]))
        edges.update([(0, B[i]), (0, C[i])])
    M = [(B[i], C[(i + 1) % d]) for i in range(d)]
    return 2 * d + 1, sorted(edges), [0], B, M


def forest_coloring(n, edges, d):
    """Construct a d-edge-colouring when the d-core is a forest."""
    star = [set() for _ in range(n)]
    for u, v in edges:
        star[u].add(v)
        star[v].add(u)
    order = []
    while len(order) < len(edges):
        full = {i for i, ns in enumerate(star) if len(ns) == d}
        if full:
            leaves = [u for u in sorted(full) if len(star[u] & full) <= 1]
            if not leaves:
                raise ValueError("cyclic d-core for this matching")
            x = leaves[0]
        else:
            x = next(i for i, ns in enumerate(star) if ns)
        y = min(star[x])
        order.append((x, y))
        star[x].remove(y)
        star[y].remove(x)
    return paint_base(n, d, {}, reversed(order))


def one_shore(n, edges, A, B):
    """Preserve matched full B, saturate full C, and test the residual d-core."""
    A, H, adj, deg, d, _, _ = prepare(n, edges, A)
    B = set(B)
    C = H - B
    assert all((u in B) != (v in B) for u in H for v in adj[u])
    required_B = {u for u in B if deg[u] == d and d > 0}
    initial = matching(required_B, adj)
    # M in the bipartite C -- (A union B) graph. Occupied right vertices never
    # become free when augmenting from an uncovered C along an alternating path.
    left_mate = {}
    right_mate = {}
    for u, v in initial:
        c, b = (v, u) if u in B else (u, v)
        left_mate[c] = b
        right_mate[b] = c
    neighbours = {c: set() for c in C}
    for u, v in edges:
        if u in C:
            neighbours[u].add(v)
        if v in C:
            neighbours[v].add(u)
    for root in sorted(c for c in C if deg[c] == d and d > 0 and c not in left_mate):
        queue = deque([root])
        parent = {root: None}
        end = None
        while queue and end is None:
            u = queue.popleft()
            for v in sorted(neighbours[u]):
                w = right_mate.get(v)
                if w is None or deg[w] < d:
                    end = u, v
                    break
                if w not in parent:
                    parent[w] = u, v
                    queue.append(w)
        assert end is not None
        u, v = end
        if v in right_mate:
            del left_mate[right_mate[v]]
        while end is not None:
            u, v = end
            left_mate[u] = v
            right_mate[v] = u
            end = parent[u]
    X, Y = d, d + 1
    protected = {edge(c, v): X if v in B else Y for c, v in left_mate.items()}
    if required_B.issubset(right_mate):
        initial_old = cut_coloring(
            [
                (b, c)
                for b in sorted(B)
                for c in sorted(adj[b])
                if edge(b, c) not in protected
            ],
            d,
        )
        cut = [
            (u, v) if u in A else (v, u)
            for u, v in edges
            if (u in A or v in A) and (u, v) not in protected
        ]
        ec, swaps = paint_base(n, d, initial_old, cut)
    else:
        ec, swaps = forest_coloring(n, [e for e in edges if e not in protected], d)
    used = defaultdict(set)
    for (u, v), c in ec.items():
        used[u].add(c)
        used[v].add(c)
    points = {a: X for a in A}
    points.update({b: Y for b in B})
    points.update({c: min(set(range(d)) - used[c]) if d else Y for c in C})
    ec.update(protected)
    return [points[i] for i in range(n)] + [ec[e] for e in edges], swaps

"""Independent combinatorial checks, using only the Python standard library."""

import hashlib
import itertools
import json
import random
from collections import Counter, deque


def edge(a, b):
    return (a, b) if a < b else (b, a)


def adjacency(n, edges):
    adj = [set() for _ in range(n)]
    for a, b in edges:
        assert 0 <= a < b < n and b not in adj[a]
        adj[a].add(b)
        adj[b].add(a)
    return adj


def feed(digest, value):
    row = json.dumps(value, ensure_ascii=True, separators=(",", ":"))
    digest.update((row + "\n").encode("ascii"))


def pop(mask):
    return bin(mask).count("1")


def edge_solution(n, edges, k, labels=None):
    """Direct edge-list search. No reduction to clauses or solver libraries."""
    edges = sorted(edges)
    full = (1 << k) - 1
    allowed = [
        full if labels is None else full & ~(1 << labels[a]) & ~(1 << labels[b])
        for a, b in edges
    ]
    used = [0] * n
    word = [-1] * len(edges)

    def visit(todo):
        if not todo:
            return True
        best = len(todo)
        smallest = k + 1
        for j, idx in enumerate(todo):
            a, b = edges[idx]
            choices = allowed[idx] & ~(used[a] | used[b])
            count = pop(choices)
            if count < smallest:
                best, smallest, mask = j, count, choices
                if count == 0:
                    return False
        idx = todo[best]
        a, b = edges[idx]
        rest = todo[:best] + todo[best + 1 :]
        while mask:
            bit = mask & -mask
            mask ^= bit
            word[idx] = bit.bit_length() - 1
            used[a] |= bit
            used[b] |= bit
            if visit(rest):
                return True
            used[a] ^= bit
            used[b] ^= bit
        word[idx] = -1
        return False

    return word if visit(list(range(len(edges)))) else None


def validate_edges(n, edges, word, k, labels=None):
    assert word is not None and len(word) == len(edges)
    stars = [[] for _ in range(n)]
    for (a, b), c in zip(sorted(edges), word):
        assert 0 <= c < k
        if labels is not None:
            assert labels[a] != labels[b] and c not in (labels[a], labels[b])
        stars[a].append(c)
        stars[b].append(c)
    assert all(len(star) == len(set(star)) for star in stars)


def canonical(n, edges):
    """Canonical bit string up to vertex permutation, sorting degree classes first."""
    adj = adjacency(n, edges)
    classes = {}
    for v in range(n):
        classes.setdefault(len(adj[v]), []).append(v)
    orderings = [itertools.permutations(classes[d]) for d in sorted(classes)]
    pairs = list(itertools.combinations(range(n), 2))
    codes = []
    for blocks in itertools.product(*orderings):
        p = tuple(itertools.chain.from_iterable(blocks))
        codes.append(sum(1 << i for i, (a, b) in enumerate(pairs) if p[b] in adj[p[a]]))
    return min(codes)


def small_graphs(limit, degree=4):
    prev = {0}
    for n in range(1, limit + 1):
        old_pairs = list(itertools.combinations(range(n - 1), 2))
        pairs = list(itertools.combinations(range(n), 2))
        current = set()
        for code in sorted(prev):
            old = [e for i, e in enumerate(old_pairs) if code >> i & 1]
            adj = adjacency(n - 1, old)
            candidates = [v for v in range(n - 1) if len(adj[v]) < degree]
            for size in range(min(degree, len(candidates)) + 1):
                for nb in itertools.combinations(candidates, size):
                    current.add(canonical(n, old + [(v, n - 1) for v in nb]))
        for code in sorted(current):
            yield n, [e for i, e in enumerate(pairs) if code >> i & 1]
        prev = current


def proper_partitions(n, edges):
    adj = adjacency(n, edges)
    labels = []

    def grow(high):
        v = len(labels)
        if v == n:
            yield tuple(labels)
            return
        forbidden = {labels[w] for w in adj[v] if w < v}
        for c in range(min(high + 2, 6)):
            if c not in forbidden:
                labels.append(c)
                yield from grow(max(high, c))
                labels.pop()

    yield from grow(-1)


def named_graph(name):
    if name == "K44":
        return 8, sorted((a, b) for a in range(4) for b in range(4, 8))
    if name == "K222":
        return 6, [
            (a, b) for a, b in itertools.combinations(range(6), 2) if a // 2 != b // 2
        ]
    if name == "K5-minus-independent-pair":
        return 5, sorted(set(itertools.combinations(range(5), 2)) - {(0, 1), (2, 3)})
    if name in ("Petersen", "Petersen-plus-matching"):
        es = {edge(i, (i + 1) % 5) for i in range(5)}
        es |= {edge(5 + i, 5 + (i + 2) % 5) for i in range(5)}
        es |= {(i, 5 + i) for i in range(5)}
        if name.endswith("matching"):
            es |= {(i, 5 + (i + 1) % 5) for i in range(5)}
        return 10, sorted(es)
    if name == "Sylvester":
        es = set()
        for k in range(3):
            a = 1 + 5 * k
            es.update(set(itertools.combinations(range(a, a + 4), 2)) - {(a, a + 1)})
            es.update([(0, a + 4), (a, a + 4), (a + 1, a + 4)])
        return 16, sorted(es)
    raise ValueError(name)


def random_factors(n, rng):
    es = set()
    for _ in range(4):
        for attempt in range(1000):
            seq = list(range(n))
            rng.shuffle(seq)
            m = {edge(a, b) for a, b in zip(seq[::2], seq[1::2])}
            if not es & m:
                es.update(m)
                break
        else:
            raise AssertionError("could not generate four disjoint factors")
    return sorted(es)


def w6_cases(graph_counts=None):
    for n, es in small_graphs(6):
        c = edge_solution(n, es, 4)
        if graph_counts is not None:
            graph_counts["candidate_graphs"] += 1
            graph_counts["eligible_graphs"] += int(c is not None)
        if c is None:
            continue
        validate_edges(n, es, c, 4)
        for p in proper_partitions(n, es):
            yield "small-" + str(n), n, es, p
    rng = random.Random(526014)
    named = [
        "K44",
        "K222",
        "K5-minus-independent-pair",
        "Petersen",
        "Petersen-plus-matching",
    ]
    hosts = [(name, *named_graph(name)) for name in named]
    for n in (8, 10, 12, 16, 22, 30):
        for _ in range(5):
            hosts.append(("four-factors-" + str(n), n, random_factors(n, rng)))
    for name, n, es in hosts:
        f = edge_solution(n, es, 4)
        validate_edges(n, es, f, 4)
        adj = adjacency(n, es)
        if name in ("K44", "K222", "K5-minus-independent-pair"):
            for p in proper_partitions(n, es):
                yield name, n, es, p
            continue
        for j in range(24):
            order = list(range(n))
            rng.shuffle(order)
            labels = [-1] * n
            for v in order:
                choices = [i for i in range(6) if all(labels[w] != i for w in adj[v])]
                labels[v] = min(choices) if j % 4 == 0 else rng.choice(choices)
            yield name, n, es, tuple(labels)


def w6_check():
    counts, used = Counter(), Counter()
    small_graph_counts = Counter()
    cases, words = hashlib.sha256(), hashlib.sha256()
    for name, n, es, p in w6_cases(small_graph_counts):
        word = edge_solution(n, es, 6, p)
        validate_edges(n, es, word, 6, p)
        counts[name] += 1
        used[len(set(p))] += 1
        feed(cases, (name, n, es, p))
        feed(words, word)
    return dict(
        counts=dict(counts),
        orders_one_to_six=dict(small_graph_counts),
        label_counts=dict(used),
        cases_sha256=cases.hexdigest(),
        witnesses_sha256=words.hexdigest(),
    )


def w6_exhaustive_large():
    """Exhaust orders seven and eight, streaming all six-label partitions and solutions."""
    graph_count, class_count, inputs = Counter(), Counter(), Counter()
    cases, words = hashlib.sha256(), hashlib.sha256()
    for n, es in small_graphs(8):
        if n < 7:
            continue
        graph_count[n] += 1
        four = edge_solution(n, es, 4)
        if four is None:
            continue
        validate_edges(n, es, four, 4)
        class_count[n] += 1
        for p in proper_partitions(n, es):
            word = edge_solution(n, es, 6, p)
            validate_edges(n, es, word, 6, p)
            inputs[n] += 1
            feed(cases, (n, es, p))
            feed(words, word)
    return dict(
        graphs=dict(graph_count),
        four_edge_colourable=dict(class_count),
        inputs=dict(inputs),
        cases_sha256=cases.hexdigest(),
        words_sha256=words.hexdigest(),
    )


def components(n, edges):
    adj = adjacency(n, edges)
    left = set(range(n))
    while left:
        start = min(left)
        stack = [start]
        left.remove(start)
        out = []
        while stack:
            u = stack.pop()
            out.append(u)
            for v in sorted(adj[u] & left):
                left.remove(v)
                stack.append(v)
        yield sorted(out)


def path_plan(h, core):
    adj = adjacency(h, core)
    assert all(len(ns) <= 3 for ns in adj)
    unused = set(range(h))
    paths = []
    while unused:
        path = [min(unused)]
        unused.remove(path[0])
        for _ in range(2):
            while adj[path[-1]] & unused:
                v = min(adj[path[-1]] & unused)
                path.append(v)
                unused.remove(v)
            path.reverse()
        paths.append(path)
    matching = set()
    forest = set()
    copies = [2] * h
    for path in paths:
        copies[path[0]] = 1
        forest.update(edge(v, w) for v, w in zip(path, path[1:]))
        offset = len(path) % 2
        matching.update(
            edge(a, b) for a, b in zip(path[offset::2], path[offset + 1 :: 2])
        )
    groups = list(components(h, set(core) - forest))
    assert all(sum(copies[v] for v in g) <= 7 for g in groups)
    return paths, matching, copies, groups


class FanPainter:
    """Edge IDs keep parallel incidences separate. Work from the live colour classes."""

    def __init__(self, n, q):
        self.q = q
        self.ends = []
        self.col = []
        self.at = [{} for _ in range(n)]
        self.stats = Counter()

    def other(self, e, v):
        a, b = self.ends[e]
        return a ^ b ^ v

    def free(self, u):
        return set(range(self.q)).difference(self.at[u])

    def put(self, e, c):
        u, v = self.ends[e]
        old = self.col[e]
        if old is not None:
            del self.at[u][old]
            del self.at[v][old]
        if c is not None:
            assert c not in self.at[u] and c not in self.at[v]
            self.at[u][c] = self.at[v][c] = e
        self.col[e] = c

    def insert(self, x, y, marker=False):
        eid = len(self.ends)
        targets = Counter(self.other(e, x) for e in self.at[x].values())
        par = targets.pop(y, 0)
        excess = sum(max(0, m - len(self.free(v))) for v, m in targets.items())
        assert self.free(x) and len(self.free(y)) > par + excess, (x, y, par, excess)
        if marker:
            self.stats["mark_steps"] += 1
            self.stats["parallel_steps"] += bool(par)
            self.stats["tight_steps"] += len(self.free(y)) == par + excess + 1
        self.ends.append((x, y))
        self.col.append(None)

        def close():
            pred = {y: None}
            todo = deque([y])
            while todo:
                v = todo.popleft()
                for c in sorted(self.free(v)):
                    if c not in self.at[x]:
                        return pred, (v, c)
                    e = self.at[x][c]
                    w = self.other(e, x)
                    if w not in pred:
                        pred[w] = (v, e)
                        todo.append(w)
            return pred, None

        parent, stop = close()
        if stop is None:
            a = min(self.free(x))
            missing = {}
            for v in parent:
                for b in sorted(self.free(v)):
                    missing.setdefault(b, []).append(v)
            b, sites = next(
                (b, sites) for b, sites in sorted(missing.items()) if len(sites) >= 2
            )
            for start in sites:
                v, c, chain = start, a, []
                while c in self.at[v]:
                    e = self.at[v][c]
                    chain.append((e, c))
                    v = self.other(e, v)
                    c = a + b - c
                if v == x:
                    continue
                for e, _ in chain:
                    self.put(e, None)
                for e, c in chain:
                    self.put(e, a + b - c)
                break
            else:
                raise AssertionError("alternating components")
            parent, stop = close()
            assert stop is not None
            self.stats["marker_swaps" if marker else "ordinary_swaps"] += 1
        v, c = stop
        while v != y:
            v, e = parent[v]
            old = self.col[e]
            self.put(e, c)
            c = old
        self.put(eid, c)
        return eid


def validate_total(n, edges, points, colors, bound):
    assert len(points) == n and set(colors) == set(edges)
    stars = [[c] for c in points]
    for u, v in edges:
        assert points[u] != points[v]
        c = colors[u, v]
        stars[u].append(c)
        stars[v].append(c)
    assert all(0 <= c < bound for star in stars for c in star)
    assert all(len(star) == len(set(star)) for star in stars)


def build_total(h, core, n, cut, matching, copies, groups, schedule, choose):
    all_edges = sorted(set(core) | set(cut))
    adj = adjacency(n, all_edges)
    assert all(u < h <= v for u, v in cut)
    d = max(map(len, adj), default=0)
    q = d + 1
    paint = FanPainter(n + len(groups), q)
    physical = {e: paint.insert(*e) for e in all_edges if e not in matching}
    dest = {v: n + i for i, g in enumerate(groups) for v in g}
    marks = [[] for _ in range(h)]
    for v in schedule:
        marks[v].append(paint.insert(v, dest[v], True))
    assert [len(row) for row in marks] == copies
    tables = [set(paint.col[e] for e in row) for row in marks]
    chosen = choose(tables)
    points = chosen + [q] * (n - h)
    colors = {e: q if e in matching else paint.col[physical[e]] for e in all_edges}
    validate_total(n, all_edges, points, colors, q + 1)
    return [points, [colors[e] for e in all_edges]], paint.stats


def full_host(h, core, d, seed):
    """Shared cut neighbours, with every real core vertex attaining d."""
    rng = random.Random(seed)
    adj = adjacency(h, core)
    a = max(h, d)
    cut = []
    loads = [0] * a
    for v in range(h):
        order = list(range(a))
        rng.shuffle(order)
        order.sort(key=lambda u: loads[u])
        for u in order[: d - len(adj[v])]:
            cut.append((v, h + u))
            loads[u] += 1
    assert max(loads, default=0) <= d
    return h + a, sorted(cut)


def path_points(paths, tables):
    points = [-1] * len(tables)
    for path in paths:
        prev = -1
        for v in path:
            points[v] = min(tables[v] - {prev})
            prev = points[v]
    return points


def run_paths(h, core, d, seed):
    paths, m, copies, groups = path_plan(h, core)
    n, cut = full_host(h, core, d, seed)
    schedule = [v for g in groups for v in g for _ in range(copies[v])]
    word, counters = build_total(
        h, core, n, cut, m, copies, groups, schedule, lambda t: path_points(paths, t)
    )
    return word, counters, max((sum(copies[v] for v in g) for g in groups), default=0)


def flower_snark(k):
    assert k >= 5 and k % 2
    es = set()
    for i in range(k):
        a, b, c, d = range(4 * i, 4 * i + 4)
        es.update((a, x) for x in (b, c, d))
        j = (i + 1) % k
        es.add(edge(b, 4 * j + 1))
        es.add(edge(c, 4 * j + (3 if j == 0 else 2)))
        es.add(edge(d, 4 * j + (2 if j == 0 else 3)))
    return 4 * k, sorted(es)


def covering_matching(h, core):
    """Exact small-instance reference; prefer cubic coverage, then cardinality."""
    from functools import lru_cache

    adj = adjacency(h, core)
    heavy = {v for v in range(h) if len(adj[v]) == 3}

    @lru_cache(None)
    def best(mask):
        if not mask:
            return 0, 0, ()
        v = (mask & -mask).bit_length() - 1
        remaining = mask ^ (1 << v)
        result = best(remaining)
        for w in sorted(adj[v]):
            if remaining >> w & 1:
                covered, size, pairs = best(remaining ^ (1 << w))
                result = max(
                    result,
                    (
                        covered + (v in heavy) + (w in heavy),
                        size + 1,
                        ((v, w),) + pairs,
                    ),
                )
        return result

    count, size, es = best((1 << h) - 1)
    assert size == len(es)
    return count == len(heavy), set(es)


def lines(h, es):
    adj = adjacency(h, es)
    out = []
    for group in components(h, es):
        v = min(group, key=lambda i: (len(adj[i]), i))
        seq = [v]
        while adj[seq[-1]] - set(seq):
            seq.append(min(adj[seq[-1]] - set(seq)))
        assert set(seq) == set(group)
        out.append((seq, len(seq) > 2 and seq[0] in adj[seq[-1]]))
    return out


def circle_points(seq, tables):
    for initial in sorted(tables[seq[0]]):
        # Maintain all reachable last colours, retaining one reconstruction.
        state = {initial: [initial]}
        for v in seq[1:]:
            state = {
                c: prior + [c]
                for b, prior in state.items()
                for c in sorted(tables[v])
                if c != b
            }
        for c, answer in sorted(state.items()):
            if c != initial:
                return dict(zip(seq, answer))
    raise AssertionError("cycle boundary cannot be closed")


def split_root_total(h, core, n, cut, m):
    mate = {v: w for a, b in m for v, w in ((a, b), (b, a))}
    q = max(map(len, adjacency(n, sorted(set(core) | set(cut)))), default=0) + 1
    units = lines(h, set(core) - m)
    unit = {v: i for i, (seq, _) in enumerate(units) for v in seq}
    linked = {i: [] for i in range(len(units))}
    for a, b in sorted(m):
        if unit[a] != unit[b]:
            linked[unit[a]].append((unit[b], a))
            linked[unit[b]].append((unit[a], b))
    special = {
        i
        for i, (seq, cyc) in enumerate(units)
        if cyc
        and len(seq) % 2
        and all(v in mate for v in seq)
        and all(unit[mate[v]] != i for v in seq)
    }
    order = sorted(set(range(len(units))) - special)
    reached = set(order)
    roots = {}
    first = set()

    def children():
        k = 0
        while k < len(order):
            a = order[k]
            k += 1
            for b, v in sorted(linked[a]):
                if b not in reached:
                    reached.add(b)
                    roots[b] = mate[v]
                    order.append(b)

    children()
    while len(reached) < len(units):
        a = min(special - reached)
        b, r = min(linked[a])
        assert b not in reached and a != b
        reached.update((a, b))
        roots[a], roots[b] = r, mate[r]
        first.add(a)
        order.extend((a, b))
        children()

    root_set = set(roots.values())
    bucket = {v: n + j for j, e in enumerate(sorted(m)) for v in e}
    paint = FanPainter(n + len(m), q)
    es = sorted(set(core) | set(cut))
    ids = {e: paint.insert(*e) for e in es if e not in m}
    marks = [[] for _ in range(h)]
    for v in sorted(set(mate) - root_set):
        for _ in range(2):
            marks[v].append(paint.insert(v, bucket[v], True))
    cuts = set()
    requests = []
    for i, (seq, cyc) in enumerate(units):
        if i in special:
            v = roots[i]
            j = seq.index(v)
            near = [seq[j - 1], seq[(j + 1) % len(seq)]]
            assert bucket[near[0]] != bucket[near[1]]
            requests.extend((v, w) for w in near)
        else:
            for j, v in enumerate(seq):
                if v not in mate and (j or cyc):
                    w = seq[j - 1]
                    assert w in mate and w not in root_set
                    cuts.add(edge(v, w))
                    requests.append((v, w))
    for v, w in requests:
        marks[v].append(paint.insert(v, bucket[w], True))
    tables = [
        {paint.col[e] for e in mark} if mark else {min(paint.free(v))}
        for v, mark in enumerate(marks)
    ]
    points = {}
    for i in order:
        seq, cyc = units[i]
        if i in special:
            r = roots[i]
            assert i in first or mate[r] in points
            c = min(tables[r] - {points.get(mate[r], -1)})
            j = seq.index(r)
            rotation = seq[j:] + seq[:j]
            if c in tables[rotation[-1]]:
                rotation = rotation[:1] + rotation[:0:-1]
            assert c not in tables[rotation[-1]]
            points[r] = c
            for a, b in zip(rotation, rotation[1:]):
                points[b] = min(tables[b] - {points[a]})
        elif cyc and all(v in mate for v in seq):
            points.update(circle_points(seq, tables))
        else:
            segments = []
            if cyc:
                k = next(j for j, v in enumerate(seq) if v not in mate)
                seq = seq[k:] + seq[:k]
            for j, v in enumerate(seq):
                if not j or edge(seq[j - 1], v) in cuts:
                    segments.append([])
                segments[-1].append(v)
            for seg in segments:
                assert all(v in mate for v in seg[1:])
                prev = -1
                for v in seg:
                    points[v] = prev = min(tables[v] - {prev})
    colors = {e: q if e in m else paint.col[ids[e]] for e in es}
    pts = [points[v] for v in range(h)] + [q] * (n - h)
    validate_total(n, es, pts, colors, q + 1)
    max_load = max((len(star) for star in paint.at[n:]), default=0)
    assert max_load <= 6
    return [pts, [colors[e] for e in es]], dict(
        special=len(special),
        mutual=len(first),
        holes=h - len(mate),
        max_load=max_load,
        **paint.stats,
    )


def cactus_block_test(blocks, d, seed):
    """A rooted tree of odd cycle blocks. Each tuple starts at the already built parent."""
    h = 1 + max(v for block in blocks for v in block)
    core = set()
    m = set()
    groups = [[0]]
    copies = [2] * h
    copies[0] = 1
    schedule = [0]
    used = {0}
    for seq in blocks:
        assert seq[0] in used and len(seq) % 2 and len(seq) >= 3
        assert len(set(seq)) == len(seq) and not used.intersection(seq[1:])
        used.update(seq)
        core.update(edge(a, b) for a, b in zip(seq, seq[1:] + seq[:1]))
        m.update(edge(a, b) for a, b in zip(seq[1::2], seq[2::2]))
        groups.append(seq[1:3])
        groups.extend([v] for v in seq[3:])
        schedule.extend(v for v in seq[1:] for _ in range(2))
    assert used == set(range(h))
    n, cut = full_host(h, core, d, seed)

    def choose(tables):
        points = [-1] * h
        points[0] = min(tables[0])
        for seq in blocks:
            points[seq[1]] = min(tables[seq[1]] - {points[seq[0]]})
            parent = seq[0]
            for v in reversed(seq[2:]):
                points[v] = min(tables[v] - {points[parent]})
                parent = v
        return points

    return build_total(h, core, n, cut, m, copies, groups, schedule, choose)


def w6_two_matchings(n, es, p, f):
    """Construct using two whole factors in distinct eligible label colours."""
    fs = [set() for _ in range(4)]
    for (u, v), c in zip(es, f):
        fs[c].update((p[u], p[v]))
    for a, b in itertools.permutations(range(4), 2):
        for x in sorted(set(range(6)) - fs[a]):
            for y in sorted(set(range(6)) - fs[b] - {x}):
                rem = [e for e, c in zip(es, f) if c not in (a, b)]
                palette = set(range(6)) - {x, y}
                lists = {e: palette - {p[e[0]], p[e[1]]} for e in rem}
                colors = {e: x if c == a else y for e, c in zip(es, f) if c in (a, b)}
                for seq, cyc in lines(n, rem):
                    items = [edge(v, w) for v, w in zip(seq, seq[1:])]
                    if cyc:
                        assert not len(seq) % 2
                        items.append(edge(seq[-1], seq[0]))
                        colors.update(circle_points(items, lists))
                    else:
                        prev = -1
                        for e in items:
                            colors[e] = prev = min(lists[e] - {prev})
                word = [colors[e] for e in es]
                validate_edges(n, es, word, 6, p)
                return word
    return None


def repair_audit():
    """Enumerate injective assignments of marker colors to the leaves of an odd-cycle root."""
    cases = repairs = 0
    for q in range(5, 9):
        # Normalise the root colour to zero, and the incident leaf-edge colours to 1,...,k.
        # Generate all possible ordered distinct leaf marks avoiding their own physical edges.
        for k in range(q - 3):
            for labels in itertools.permutations(range(q), k):
                if any(c == i + 1 for i, c in enumerate(labels)):
                    continue
                edgecols = list(range(1, k + 1))
                pts = list(labels)
                for i, c in enumerate(labels):
                    if c == 0:
                        pts[i], edgecols[i] = edgecols[i], q
                        repairs += 1
                assert all(c and c != e for c, e in zip(pts, edgecols))
                assert len(set(edgecols)) == k
                cases += 1
    return dict(local_assignments=cases, repairs=repairs)


def collect():
    totals = Counter()
    sumwords = hashlib.sha256()
    maxloads = Counter()
    specialstats = Counter()

    def check_path(h, es, d, seed):
        word, stats, load = run_paths(h, es, d, seed)
        feed(sumwords, ("path", h, es, d, seed, word))
        totals.update(stats)
        totals["path_hosts"] += 1
        maxloads[load] += 1

    def check_split(h, es, d, seed, m):
        n, cut = full_host(h, es, d, seed)
        word, stats = split_root_total(h, es, n, cut, m)
        feed(sumwords, ("split", h, es, d, seed, word))
        specialstats["hosts"] += 1
        specialstats["six_buckets"] += stats["max_load"] == 6
        specialstats["special_cycles"] += stats["special"]
        specialstats["mutual_roots"] += stats["mutual"]
        specialstats["holes"] += stats["holes"]
        specialstats["marker_swaps"] += stats.get("marker_swaps", 0)

    for h, es in small_graphs(7, 3):
        # This new corpus includes every subcubic isomorphism class up to order seven.
        d = 9 + (len(es) + h) % 4
        check_path(h, es, d, h * 19 + len(es))
        cover, m = covering_matching(h, es)
        if cover:
            check_split(h, es, 7 + (len(es) % 2), h + 101, m)
    rng = random.Random(202612075)
    for name in ("Petersen", "Sylvester"):
        h, es = named_graph(name)
        cover, m = covering_matching(h, es)
        assert cover == (name == "Petersen")
        if not cover:
            assert len(m) == 7 and any(0 in e for e in m)
        for i, d in enumerate((9, 10, 11, 14, 31)):
            check_path(h, es, d, i + 581)
        if cover:
            check_split(h, es, 7, 103, {(i, i + 5) for i in range(5)})
    for k in (5, 7, 9):
        h, es = flower_snark(k)
        check_path(h, es, 9, k)
    for i in range(180):
        h = rng.randrange(8, 35)
        seq = list(itertools.combinations(range(h), 2))
        rng.shuffle(seq)
        degrees = [0] * h
        es = []
        for v, w in seq:
            if degrees[v] < 3 and degrees[w] < 3 and rng.random() < 0.64:
                degrees[v] += 1
                degrees[w] += 1
                es.append((v, w))
        check_path(h, sorted(es), 9 + i % 5, i)
    # Triangles with a prescribed perfect matching between the triangle vertices force
    # every residual triangle to be special, including parents with several children.
    for count in (2, 4, 6, 8, 12):
        h = 3 * count
        for j in range(18):
            core = {
                e
                for k in range(count)
                for e in itertools.combinations(range(3 * k, 3 * k + 3), 2)
            }
            while True:
                order = list(range(h))
                rng.shuffle(order)
                m = {edge(a, b) for a, b in zip(order[::2], order[1::2])}
                if not core & m:
                    break
            es = sorted(core | m)
            check_split(h, es, 7 + j % 3, j + 933, m)
    cactusstats = Counter()
    for i in range(95):
        blocks = []
        h = 1
        for j in range(2 + i % 13):
            p = 0 if i % 4 == 0 else rng.randrange(h)
            size = rng.choice([3, 3, 5, 7])
            blocks.append([p] + list(range(h, h + size - 1)))
            h += size - 1
        es = {edge(a, b) for seq in blocks for a, b in zip(seq, seq[1:] + seq[:1])}
        degree = max(map(len, adjacency(h, es)))
        d = max(5 + i % 4, degree + 1)
        word, stats = cactus_block_test(blocks, d, i)
        feed(sumwords, ("odd-blocks", blocks, d, word))
        cactusstats["hosts"] += 1
        cactusstats["blocks"] += len(blocks)
        cactusstats["peak_core_degree"] = max(cactusstats["peak_core_degree"], degree)
        cactusstats["marker_swaps"] += stats["marker_swaps"]
    return dict(
        path=dict(totals),
        bucket_distribution=dict(maxloads),
        split=dict(specialstats),
        cactus=dict(cactusstats),
        witness_sha256=sumwords.hexdigest(),
    )


def w6_lemma_checks():
    counts = Counter()
    cache = {}
    for name, n, es, p in w6_cases():
        key = (n, tuple(es))
        if key not in cache:
            cache[key] = edge_solution(n, es, 4)
        result = w6_two_matchings(n, es, p, cache[key])
        if len(set(p)) <= 4:
            assert result is not None
        if result is not None:
            counts[len(set(p))] += 1
    # A four-factor union has at most 4 floor(s/2) edges on each odd s-set.
    k5 = list(itertools.combinations(range(5), 2))
    assert edge_solution(5, k5[:-1], 4) is None
    assert edge_solution(5, k5[:-1], 5) is not None
    return dict(verified_by_label_count=dict(counts), excluded_K5_minus_edge=True)


def best_paths_for_eight(h, core):
    """Local path-cover improvements used in the degree-eight proof."""
    adj = adjacency(h, core)
    paths = path_plan(h, core)[0]

    def closed(p):
        return len(p) >= 3 and p[-1] in adj[p[0]]

    def ends(p):
        return p if closed(p) else [p[0], p[-1]]

    def start_at(p, v):
        if closed(p):
            i = p.index(v)
            return p[i:] + p[:i]
        return p[:] if p[0] == v else p[::-1]

    while True:
        loc = {v: i for i, p in enumerate(paths) for v in p}
        endpoints = {v for p in paths for v in ends(p)}
        join = next(
            (
                (v, w)
                for v in sorted(endpoints)
                for w in sorted(adj[v] & endpoints)
                if loc[v] != loc[w]
            ),
            None,
        )
        if join:
            v, w = join
            merged = start_at(paths[loc[v]], v)[::-1] + start_at(paths[loc[w]], w)
            paths = [p for i, p in enumerate(paths) if i not in (loc[v], loc[w])] + [
                merged
            ]
            continue
        start = next((p[0] for p in paths if len(p) == 1 and len(adj[p[0]]) >= 2), None)
        if start is None:
            break
        queue = deque([(start, [])])
        seen = {start}
        done = False
        while queue and not done:
            v, moves = queue.popleft()
            state = [p[:] for p in paths]
            single = loc[start]
            for slot, old, new in moves:
                seg = state[slot]
                seg[seg.index(new)] = old
                state[single] = [new]
            assert state[single] == [v]
            if len(adj[v]) < 2:
                paths = state
                done = True
                break
            live = {z: i for i, p in enumerate(state) for z in p}
            for w in sorted(adj[v]):
                slot = live[w]
                seg = state[slot]
                if w in ends(seg):
                    state[slot] = [v] + start_at(seg, w)
                    paths = [p for i, p in enumerate(state) if i != single]
                    done = True
                    break
                if len(seg) >= 4:
                    i = seg.index(w)
                    if i < 2:
                        seg = seg[::-1]
                        i = seg.index(w)
                    assert i >= 2
                    state[slot], state[single] = seg[:i], [v] + seg[i:]
                    paths = state
                    done = True
                    break
                assert len(seg) == 3 and seg[1] == w
                for z in (seg[0], seg[2]):
                    if z not in seen:
                        seen.add(z)
                        queue.append((z, moves + [(slot, v, z)]))
        assert done, "counting the reachable endpoints contradicts maximum degree three"
    out = []
    for seq in paths:
        if closed(seq) and len(seq) % 2:
            n = len(seq)
            changed = False
            for i, j in itertools.combinations(range(n), 2):
                if (j - i) in (1, n - 1) or seq[j] not in adj[seq[i]]:
                    continue
                if seq[(j + 1) % n] in adj[seq[(i + 1) % n]]:
                    continue
                seg = (
                    seq[i + 1 : j + 1]
                    + [seq[i]]
                    + list(reversed(seq[:i]))
                    + list(reversed(seq[j + 1 :]))
                )
                assert set(seg) == set(seq) and all(
                    b in adj[a] for a, b in zip(seg, seg[1:])
                )
                assert not closed(seg)
                out.append((seg, False))
                changed = True
                break
            if changed:
                continue
            assert sum(len(adj[v] & set(seq)) for v in seq) == 2 * n
        out.append((seq, closed(seq)))
    return out


def eight_total(h, core, d, seed):
    units = best_paths_for_eight(h, core)
    adj = adjacency(h, core)
    m, forest = set(), set()
    copies = [2] * h
    source = {}
    for j, (p, closed) in enumerate(units):
        if closed and len(p) % 2:
            i = min(range(len(p)), key=lambda i: len(adj[p[i]]))
            p = p[i:] + p[:i]
            units[j] = (p, closed)
            source[p[0]] = p[1]
        if not closed or len(p) % 2:
            copies[p[0]] = 1
        offset = len(p) % 2
        m.update(edge(v, w) for v, w in zip(p[offset::2], p[offset + 1 :: 2]))
        forest.update(edge(v, w) for v, w in zip(p, p[1:]))
        if closed and not len(p) % 2:
            forest.add(edge(p[-1], p[0]))
    groups = list(components(h, set(core) - forest))
    big, small = [], []
    for g in groups:
        if sum(copies[v] for v in g) == 7:
            (r,) = set(source) & set(g)
            assert source[r] not in g
            big.append([v for v in g if v != r] + [r])
        else:
            assert sum(copies[v] for v in g) <= 6
            small.append(g)

    def choose(tables):
        pts = {}
        for p, cyc in units:
            if cyc and not len(p) % 2:
                pts.update(circle_points(p, tables))
            else:
                prev = -1
                for v in p:
                    pts[v] = prev = min(tables[v] - {prev})
        return [pts[v] for v in range(h)]

    n, cut = full_host(h, core, d, seed)
    schedule = [v for g in big + small for v in g for _ in range(copies[v])]
    word, counts = build_total(h, core, n, cut, m, copies, groups, schedule, choose)
    return word, counts, len(big)


def check_eight():
    rng = random.Random(8807)
    tally = Counter()
    digest = hashlib.sha256()
    for h, es in small_graphs(7, 3):
        word, stats, big = eight_total(h, es, 8, 12 + h)
        feed(digest, (h, es, word))
        tally.update(dict(hosts=1, big=big, swaps=stats["marker_swaps"]))
    for j in range(150):
        if j == 0:
            h, es = named_graph("Sylvester")
        elif j < 51:
            # Exercise different path rotations of the same bridgeless core.
            h, es = named_graph("Petersen")
        else:
            h = rng.randrange(9, 32)
            seq = list(itertools.combinations(range(h), 2))
            rng.shuffle(seq)
            deg = [0] * h
            es = []
            for u, v in seq:
                if max(deg[u], deg[v]) < 3 and rng.random() < 0.65:
                    es.append((u, v))
                    deg[u] += 1
                    deg[v] += 1
        perm = list(range(h))
        rng.shuffle(perm)
        es = sorted(edge(perm[u], perm[v]) for u, v in es)
        word, stats, big = eight_total(h, es, 8, j)
        feed(digest, (h, es, word))
        tally.update(dict(hosts=1, big=big, swaps=stats["marker_swaps"]))
    return dict(tally, sha256=digest.hexdigest())


def sylvester_certificate(d):
    """Check the published order against an adversarial cut and one explicit host."""
    h, edges = named_graph("Sylvester")
    paths = [[9, 7, 8, 6, 10, 0, 5, 1, 3, 2, 4], [15, 11, 13, 12, 14]]
    order = [
        15,
        14,
        14,
        13,
        11,
        11,
        13,
        12,
        12,
        10,
        10,
        9,
        8,
        8,
        7,
        7,
        6,
        6,
        5,
        5,
        4,
        4,
        3,
        1,
        1,
        3,
        2,
        2,
        0,
        0,
    ]
    assert sorted(v for path in paths for v in path) == list(range(h))
    retained = {edge(u, v) for path in paths for u, v in zip(path, path[1:])}
    assert retained <= set(edges)
    matching = {edge(u, v) for path in paths for u, v in zip(path[1::2], path[2::2])}
    copies = [1 if v in {path[0] for path in paths} else 2 for v in range(h)]
    groups = list(components(h, set(edges) - retained))
    group = {v: i for i, g in enumerate(groups) for v in g}
    physical = adjacency(h, set(edges) - matching)
    covered = {v for e in matching for v in e}
    degree = [d - int(v in covered) for v in range(h)]
    multiplicity = [0] * h
    load = [0] * len(groups)
    margins = []
    q = d + 1
    for v in order:
        z = sum(degree[w] == q for w in physical[v])
        margin = q - load[group[v]] - z - multiplicity[v]
        assert degree[v] < q and margin > 0
        margins.append(margin)
        degree[v] += 1
        load[group[v]] += 1
        multiplicity[v] += 1
    assert multiplicity == copies
    n, cut = full_host(h, edges, d, 721)
    build_total(
        h,
        edges,
        n,
        cut,
        matching,
        copies,
        groups,
        order,
        lambda t: path_points(paths, t),
    )
    return dict(
        paths=paths, groups=[sorted(g) for g in groups], order=order, margins=margins
    )


def mixed_bouquet_check():
    rng = random.Random(64001)
    digest = hashlib.sha256()
    count = Counter()
    for case in range(65):
        core = set()
        m = set()
        h = 1
        sizes = [3, 4] + [rng.randint(3, 10) for _ in range(1 + case % 7)]
        seqs = []
        parent_group = [0]
        groups = [parent_group]
        leaves = []
        for k in sizes:
            row = list(range(h, h + k - 1))
            h += k - 1
            seq = [0] + row
            seqs.append(seq)
            core.update(edge(a, b) for a, b in zip(seq, seq[1:] + seq[:1]))
            if k % 2 == 0:
                parent_group.append(row[0])
                row = row[1:]
            m.update(edge(a, b) for a, b in zip(row[::2], row[1::2]))
            groups.append(row[:2])
            groups.extend([[v] for v in row[2:]])
        for j in range(case % 8):
            core.add((0, h))
            leaves.append(h)
            parent_group.append(h)
            h += 1
        copies = [1 if v in parent_group else 2 for v in range(h)]
        schedule = [v for g in groups for v in g for _ in range(copies[v])]
        d = len(sizes) * 2 + len(leaves) + case % 3
        n, cut = full_host(h, core, d, case)

        def choose(tables):
            pts = [-1] * h
            for v in parent_group:
                pts[v] = min(tables[v])
            for seq in seqs:
                j = 1 if len(seq) % 2 else 2
                u = seq[j]
                pts[u] = min(tables[u] - {pts[seq[j - 1]]})
                prev = pts[0]
                for v in reversed(seq[j + 1 :]):
                    pts[v] = prev = min(tables[v] - {prev})
            return pts

        word, stats = build_total(h, core, n, cut, m, copies, groups, schedule, choose)
        feed(digest, (sizes, leaves, d, word))
        count["hosts"] += 1
        count["even_cycles"] += sum(k % 2 == 0 for k in sizes)
        count["odd_cycles"] += sum(k % 2 == 1 for k in sizes)
        count["swaps"] += stats["marker_swaps"]
    return dict(count, sha256=digest.hexdigest())


def signed_factorizations(n, es):
    """Fix the colours at vertex zero; every orbit has exactly 4! copies of one sign."""
    es = sorted(es)
    adj = adjacency(n, es)
    assert n % 2 == 0 and all(len(ns) == 4 for ns in adj)
    stars = [[i for i, e in enumerate(es) if v in e] for v in range(n)]
    shades = [-1] * len(es)
    used = [0] * n
    for c, i in enumerate(stars[0]):
        shades[i] = c
        a, b = es[i]
        used[a] |= 1 << c
        used[b] |= 1 << c
    signs = [0, 0]

    def visit(left):
        if not left:
            inv = sum(
                shades[i] > shades[j]
                for st in stars
                for i, j in itertools.combinations(st, 2)
            )
            signs[inv % 2] += 1
            return

        def options(i):
            a, b = es[i]
            return 15 & ~(used[a] | used[b])

        i = min(left, key=lambda item: pop(options(item)))
        a, b = es[i]
        opts = options(i)
        while opts:
            bit = opts & -opts
            opts ^= bit
            used[a] |= bit
            used[b] |= bit
            shades[i] = bit.bit_length() - 1
            visit([j for j in left if j != i])
            used[a] ^= bit
            used[b] ^= bit

    visit([i for i, c in enumerate(shades) if c < 0])
    return dict(
        positive=signs[0], negative=signs[1], coefficient=24 * (signs[0] - signs[1])
    )


def zero_coefficient():
    es = [
        (0, 1),
        (0, 2),
        (0, 5),
        (0, 7),
        (1, 3),
        (1, 5),
        (1, 6),
        (2, 3),
        (2, 4),
        (2, 5),
        (3, 4),
        (3, 6),
        (4, 6),
        (4, 7),
        (5, 7),
        (6, 7),
    ]
    signs = signed_factorizations(8, es)
    assert signs["positive"] == signs["negative"] == 2
    tested = 0
    for p in proper_partitions(8, es):
        validate_edges(8, es, edge_solution(8, es, 6, p), 6, p)
        tested += 1
    return dict(signs, proper_label_partitions=tested)


def weak_four_check():
    """Preserve prescribed colours on the entire host, including the cut vertices."""
    hosts = []
    for n in range(4, 26):
        # Path squares contain triangles; the fan has vertices of unbounded degree.
        square = [(u, v) for u, v in itertools.combinations(range(n), 2) if v - u <= 2]
        hosts.append((n, square, [u % 3 for u in range(n)]))
        fan = [(0, v) for v in range(1, n)] + [(v, v + 1) for v in range(1, n - 1)]
        hosts.append((n, fan, [2] + [u % 2 for u in range(1, n)]))
    cube = sorted((u, u ^ bit) for u in range(8) for bit in (1, 2, 4) if u < u ^ bit)
    hosts.append((8, cube, [pop(u) % 2 for u in range(8)]))
    digest = hashlib.sha256()
    for seed, (h, core, prescribed) in enumerate(hosts):
        d = max(map(len, adjacency(h, core))) + 2 + seed % 3
        n, cut = full_host(h, core, d, seed)
        labels = prescribed + [3] * (n - h)
        es = sorted(core + cut)
        paint = FanPainter(n, d + 1)
        ids = {e: paint.insert(*e) for e in es}
        colors = {e: paint.col[i] + 2 for e, i in ids.items() if paint.col[i] >= 2}
        low = [e for e in es if e not in colors]
        choices = {e: set(range(4)) - {labels[e[0]], labels[e[1]]} for e in low}
        for seq, cycle in lines(n, low):
            items = [edge(u, v) for u, v in zip(seq, seq[1:])]
            if cycle:
                assert len(seq) % 2 == 0
                items.append(edge(seq[-1], seq[0]))
                colors.update(circle_points(items, choices))
            else:
                previous = -1
                for e in items:
                    colors[e] = previous = min(choices[e] - {previous})
        validate_total(n, es, labels, colors, d + 3)
        feed(digest, [labels, [colors[e] for e in es]])
    return dict(hosts=len(hosts), sha256=digest.hexdigest())


def grafted_blocks_check():
    """Exercise mixed flowers and stars followed by odd blocks on arbitrary vertices."""
    digest = hashlib.sha256()
    count = Counter()
    for seed in range(40):
        rng = random.Random(50109 + seed)
        leaf_count = 4 + seed % 5
        leaves = list(range(1, leaf_count + 1))
        h = leaf_count + 1
        core = {edge(0, v) for v in leaves}
        singles = [0] + leaves
        matching, groups, blocks = set(), [], []

        def add_cycle(parent, length):
            nonlocal h
            seq = [parent] + list(range(h, h + length - 1))
            h += length - 1
            core.update(edge(u, v) for u, v in zip(seq, seq[1:] + seq[:1]))
            first = 1 if length % 2 else 2
            if first == 2:
                singles.append(seq[1])
            matching.update(
                edge(u, v) for u, v in zip(seq[first::2], seq[first + 1 :: 2])
            )
            groups.append(seq[first : first + 2])
            groups.extend([v] for v in seq[first + 2 :])
            blocks.append((seq, first))

        if seed % 2:
            for length in (3, 4, 6):
                add_cycle(0, length)
        else:
            matching.add(edge(0, leaves[-1]))
        for _ in range(3 + seed % 5):
            # Keep the root of a star at the degree of that star in some examples.
            add_cycle(rng.randrange(1, h), rng.choice([3, 5, 7]))
        groups.insert(0, singles)
        copies = [2] * h
        for v in singles:
            copies[v] = 1
        schedule = [v for group in groups for v in group for _ in range(copies[v])]
        d = max(5, max(map(len, adjacency(h, core)))) + seed % 2
        n, cut = full_host(h, core, d, seed + 405)

        def choose(tables):
            pts = [-1] * h
            for v in singles:
                pts[v] = min(tables[v])
            for seq, first in blocks:
                pts[seq[first]] = min(tables[seq[first]] - {pts[seq[first - 1]]})
                prev = pts[seq[0]]
                for v in reversed(seq[first + 1 :]):
                    pts[v] = prev = min(tables[v] - {prev})
            return pts

        word, _ = build_total(
            h, core, n, cut, matching, copies, groups, schedule, choose
        )
        count["hosts"] += 1
        count["saturated_stars"] += not seed % 2 and d == leaf_count
        feed(digest, [blocks, sorted(core), word])
    assert count["saturated_stars"] > 0
    return dict(count, sha256=digest.hexdigest())


def bridge_matching_check():
    """Compare matching saturation with the full prescribed-vertex Tutte inequalities."""
    tally = Counter()
    for n, es in small_graphs(7, 3):
        adj = adjacency(n, es)
        cubic = {v for v in range(n) if len(adj[v]) == 3}
        has_cover, _ = covering_matching(n, es)
        passes = True
        for mask in range(1 << n):
            remain = {v for v in range(n) if not mask >> v & 1}
            odd = 0
            while remain:
                start = min(remain)
                remain.remove(start)
                found, todo = {start}, [start]
                while todo:
                    new = adj[todo.pop()] & remain
                    remain.difference_update(new)
                    found.update(new)
                    todo.extend(new)
                odd += len(found) % 2 and found <= cubic
            if odd > pop(mask):
                passes = False
                break
        assert has_cover == passes
        tally["small"] += 1

    # Start with two five-vertex shores, in each of which 4 (or 9) is the port.
    shores = set()
    for a in (0, 5):
        shores.update(set(itertools.combinations(range(a, a + 4), 2)) - {(a, a + 1)})
        shores.update(((a, a + 4), (a + 1, a + 4)))
    one = shores | {(4, 9)}
    two_cubic = shores | (set(itertools.combinations(range(10, 14), 2)) - {(10, 11)})
    two_cubic.update(((4, 10), (9, 11)))
    two_no_cover = shores | {(4, 10), (9, 10)}
    for n, es, bridges, expected in (
        (10, one, 1, True),
        (14, two_cubic, 2, True),
        (11, two_no_cover, 2, False),
    ):
        observed = sum(len(list(components(n, es - {e}))) > 1 for e in es)
        assert observed == bridges
        yes, m = covering_matching(n, es)
        assert yes == expected
        if yes:
            size, cut = full_host(n, es, 7, n)
            split_root_total(n, es, size, cut, m)
        tally["bridge_examples"] += 1
    return dict(tally)


def tight_seven_group():
    """A seven-marker component in which no last incidence passes the fan inequality."""
    core = {(0, 1), (1, 2), (0, 2)}
    paths = [[0, 1, 2]]
    for i in range(3):
        center = 3 + 3 * i
        core.update(
            (edge(i, center), edge(center, center + 1), edge(center, center + 2))
        )
        paths.append([center + 1, center, center + 2])
    cover = {edge(a, b) for seq in paths for a, b in zip(seq, seq[1:])}
    matching = {edge(seq[1], seq[2]) for seq in paths}
    copies = [2] * 12
    for seq in paths:
        copies[seq[0]] = 1
    (heavy,) = (
        g for g in components(12, core - cover) if sum(copies[v] for v in g) == 7
    )
    assert set(heavy) == {0, 2, 3, 9}
    physical = adjacency(12, core - matching)
    # All four vertices reach eight with their final marks. Every incident internal
    # neighbour other than the last origin is full even if all other groups are empty.
    margins = {
        v: 2 - (copies[v] - 1) - len(physical[v].intersection(heavy)) for v in heavy
    }
    assert max(margins.values()) == 0
    n, cut = full_host(12, core, 7, 672)
    spokes = {edge(i, 3 + 3 * i) for i in range(3)}
    split_root_total(12, core, n, cut, spokes)
    return dict(last_margins=margins)

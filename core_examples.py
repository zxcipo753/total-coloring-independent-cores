"""Finite witnesses for bipartite cores, pseudoforests and precoloring extension."""

from collections import Counter
from itertools import combinations, product
import hashlib
import json
import random

from shore_coloring import one_shore
from bipartite_fan import edge
from core_coloring import pseudoforest, maximum_covering_cubics, subcubic
from weak_extension import (
    four_classes,
    matching_extension,
    one_exception,
    padded_six,
    subdivided_six,
    three_matchings,
)


def verify_word(n, es, kextra, word):
    """Check point conflicts and entire closed stars from the returned word alone."""
    assert len(word) == n + len(es) and len(set(es)) == len(es)
    stars = [[word[v]] for v in range(n)]
    for (u, v), c in zip(es, word[n:]):
        assert 0 <= u < v < n and word[u] != word[v]
        stars[u].append(c)
        stars[v].append(c)
    d = max((len(s) - 1 for s in stars), default=0)
    assert all(len(s) == len(set(s)) for s in stars)
    assert all(type(c) is int and 0 <= c < d + kextra for c in word)
    return d


def independent_structure(h, es):
    # Edge / vertex excess in each component by union-find; no constructor traversal.
    rep = list(range(h))

    def root(v):
        while v != rep[v]:
            v = rep[v]
        return v

    for u, v in es:
        rep[root(u)] = root(v)
    vertices = Counter(root(v) for v in range(h))
    sizes = Counter(root(u) for u, v in es)
    return any(sizes[v] > size for v, size in vertices.items())


def test_subcubic():
    rng = random.Random(471193)
    counts = Counter()
    max_d = max_zero = max_bucket = 0
    hsh = hashlib.sha256()

    def test(h, inside, a, cut):
        nonlocal max_d, max_zero, max_bucket
        es = sorted([(a + u, a + v) for u, v in inside] + [(u, a + v) for u, v in cut])
        word, audit = subcubic(a + h, es, set(range(a)))
        d = verify_word(a + h, es, 2, word)
        if not audit["small_base"]:
            assert all(word[v] == d + 1 for v in range(a))
            assert audit["min_margin"] > 0
        counts["cases"] += 1
        counts["small_degree_search"] += audit["small_base"]
        counts["degree_two_holes"] += audit["degree_two_holes"]
        counts["paths_with_multiple_holes"] += audit["multi_hole_paths"]
        counts["cycles_with_holes"] += audit["cycles_with_holes"]
        counts["parallel_insertions"] += audit["parallel_steps"]
        counts["marker_kempe_swaps"] += audit.get("marker_swaps", 0)
        counts["kempe_swaps_in_constructed_fans"] += audit["swaps"]
        max_zero = max(max_zero, audit["zero_neighbours"])
        max_bucket = max(max_bucket, audit["max_bucket"])
        max_d = max(max_d, d)
        hsh.update(json.dumps([a, h, es, word], separators=(",", ":")).encode() + b"\n")

    pairs = list(product(range(3), range(3, 7)))
    all_matchings = [frozenset()]
    for e in pairs:
        u, v = e
        all_matchings += [
            m | {e} for m in all_matchings if all(u not in f and v not in f for f in m)
        ]
    for mask in range(1 << len(pairs)):
        inside = {e for i, e in enumerate(pairs) if mask >> i & 1}
        deg = Counter(v for e in inside for v in e)
        if max(deg.values(), default=0) > 3 or not independent_structure(7, inside):
            continue
        adj = {v: {w for e in inside if v in e for w in e if w != v} for v in range(7)}
        m = maximum_covering_cubics(adj)
        assert m <= inside and len({v for e in m for v in e}) == 2 * len(m)
        assert len(m) == max(len(x) for x in all_matchings if x <= inside)
        assert {v for v in deg if deg[v] == 3} <= {v for e in m for v in e}
        counts["exhaustive_bicyclic_or_denser_cores"] += 1
        test(
            7,
            inside,
            2,
            [(u, v) for u in range(2) for v in range(7) if (u + v + mask) % 4],
        )
        test(7, inside, 6, list(product(range(6), range(7))))
    for i in range(96):
        t = rng.randrange(4, 16)
        inside = set()
        for offset in range(3):
            inside.update(
                (j, t + (j + offset) % t) for j in range(t) if rng.random() > 0.12
            )
        if not independent_structure(2 * t, inside):
            continue
        a = 5 + i % 12
        test(
            2 * t,
            inside,
            a,
            [(u, v) for u in range(a) for v in range(2 * t) if rng.random() < 0.56],
        )
    # A path with two unmatched ends, alongside a genuinely bicyclic core.
    joint = set(product(range(2), range(2, 5))) | {(5, 6), (5, 7), (5, 8)}
    test(9, joint, 5, list(product(range(5), range(9))))
    # Explicit small-degree base and a large cut on the bicyclic K_{2,3}.
    test(6, set(product(range(3), range(3, 6))), 0, [])
    test(
        7, set(product(range(2), range(2, 5))), 100, list(product(range(100), range(7)))
    )
    assert (
        counts["paths_with_multiple_holes"]
        and counts["cycles_with_holes"]
        and counts["marker_kempe_swaps"]
    )
    assert (
        max_zero == 2
        and max_bucket == 5
        and counts["degree_two_holes"]
        and max_d >= 100
    )
    return dict(
        counts,
        max_d=max_d,
        maximum_zero_neighbours=max_zero,
        maximum_bucket=max_bucket,
        stream_sha256=hsh.hexdigest(),
    )


def separation_family(t):
    d = 32 * t
    block_size = 2 * d + 1
    core = set()
    for j in range(t):
        s = d + 17 * j
        core.update(product(range(s, s + 2), range(s + 2, s + 5)))
        for v in (s + 5, s + 11):
            core.update(
                (v + i, v + k) for i, k in ((0, 1), (0, 2), (0, 3), (1, 4), (1, 5))
            )
    losses = [v for e in sorted(core) for v in e]
    assert len(losses) == d
    cut = {(a, v) for a in range(d) for v in range(d, block_size) if losses[a] != v}
    link = (0, 2 * d)
    local = (core | cut) - {link}
    es = sorted(
        local
        | {(u + block_size, v + block_size) for u, v in local}
        | {(0, 2 * d + block_size), (2 * d, block_size)}
    )
    A = set(range(d)) | set(range(block_size, block_size + d))
    n = 2 * block_size
    word, stats = subcubic(n, es, A)
    assert verify_word(n, es, 2, word) == d and all(
        sum(v in e for e in es) == d for v in range(n)
    )
    assert len(local) > d * (block_size // 2) and n // 2 < n - d - 1
    # These are the intersection bounds used in the proof for every possible independent set.
    for v in range(d, d + 5):
        assert sum((a, v) not in cut for a in range(d)) <= 3
    assert set(product(range(d, d + 2), range(d + 2, d + 5))) <= local
    return dict(
        n=n,
        m=len(es),
        d=d,
        per_block_edges=len(local),
        overfull_threshold=d * d,
        double_stars_per_block=2 * t,
        sha256=hashlib.sha256(bytes(word)).hexdigest(),
    )


def four_chromatic_pseudoforest(t):
    # Two regular odd blocks joined at isolated core vertices preserve both overfull subgraphs.
    assert t >= 2
    d = 6 * t
    b = 2 * d + 1
    core = {
        e for j in range(t) for e in combinations(range(d + 3 * j, d + 3 * j + 3), 2)
    }
    cut = set(product(range(d), range(d, b)))
    for u, v in enumerate(w for e in sorted(core) for w in e):
        cut.remove((u, v))
    old = core | cut
    old.remove((0, b - 1))
    es = sorted(old | {(u + b, v + b) for u, v in old} | {(0, 2 * b - 1), (b - 1, b)})
    A = set(range(d)) | set(range(b, b + d))
    n = 2 * b
    clique = next(
        (
            {a, d, d + 1, d + 2}
            for a in range(d)
            if all((a, v) in old for v in (d, d + 1, d + 2))
        ),
        None,
    )
    assert clique and all(edge(u, v) in old for u, v in combinations(clique, 2))
    assert len(old) == d * d + d // 2 - 1 > d * d and n // 2 < n - d - 1
    assert set(Counter(v for e in es for v in e).values()) == {d}
    word, info = pseudoforest(n, es, A)
    assert verify_word(n, es, 2, word) == d and len(info["guards"]) == 2 * t
    return dict(
        n=n,
        d=d,
        m=len(es),
        odd_cores=2 * t,
        clique=sorted(clique),
        per_block_edges=len(old),
        sha256=hashlib.sha256(bytes(word)).hexdigest(),
    )


def test_odd():
    rng = random.Random(8533)
    outcomes = Counter()
    hsh = hashlib.sha256()

    def test(h, inside, a, cut):
        es = sorted([(a + u, a + v) for u, v in inside] + [(u, a + v) for u, v in cut])
        word, meta = pseudoforest(a + h, es, set(range(a)))
        d = verify_word(a + h, es, 2, word)
        if not meta.get("base"):
            assert all(word[v] == d + 1 for v in range(a))
            assert meta["max_load"] <= d and meta["fan"]["min_margin"] > 0
        repairs = len(meta.get("repaired", ()))
        outcomes["leaf_repairs"] += repairs
        outcomes["max_repairs_one_host"] = max(
            outcomes["max_repairs_one_host"], repairs
        )
        outcomes["constructed"] += 1
        outcomes["guarded_odd_cycles"] += len(meta.get("guards", ()))
        outcomes["migrations"] += len(meta.get("moved", ()))
        outcomes["small_degree_search"] += bool(meta.get("base"))
        hsh.update(json.dumps([a, h, es, word], separators=(",", ":")).encode() + b"\n")
        return meta

    small_odd_core = set(combinations(range(3), 2)) | set(combinations(range(3, 6), 2))
    for d, first in ((3, {0, 2, 3}), (4, {0, 1, 3, 4}), (5, {0, 1, 2, 3, 4})):
        test(6, small_odd_core, 2, [(int(v not in first), v) for v in range(6)])
    for l in (3, 5, 7, 11):
        for rep in range(40):
            h = l + rng.randrange(18)
            inside = {edge(j, (j + 1) % l) for j in range(l)}
            inside.update((rng.randrange(j), j) for j in range(l, h))
            a = 4 + rep % 9
            test(
                h,
                inside,
                a,
                [(u, v) for u in range(a) for v in range(h) if rng.random() < 0.64],
            )
    # Two odd components and a full hub adjacent to an interior vertex, with no cut neighbour.
    h = 26
    ins = {(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (6, 7), (7, 8)}
    ins.update((6, i) for i in range(9, 17))
    test(h, ins, 1, [(0, j) for j in range(17, 26)])
    # Triangle with four full private leaves per centre, each leaf with six cut neighbours.
    h = 15
    inside = set(combinations(range(3), 2)) | {
        (v, 3 + 4 * v + i) for v in range(3) for i in range(4)
    }
    cut = [(v, v) for v in range(3)] + [
        (3 + (w - 3) * 6 + i, w) for w in range(3, 15) for i in range(6)
    ]
    special = test(h, inside, 75, cut)
    assert not special["moved"] and special["max_load"] == 7
    overload = dict(
        previous_joint_load=10,
        ordinary_colours=8,
        new_max_load=7,
        n=90,
        repaired=len(special["repaired"]),
    )
    # Several leaf-rich odd cycles in a common cut. All original vertices of H
    # are full; every one already has a neighbour in A, so no migration is possible.
    for d in (6, 7, 9, 13, 22):
        for copies in (1, 2, 4, 6):
            for rep in range(3):
                ins = set()
                h = 0
                for j in range(copies):
                    length = (3, 5, 7)[(rep + j) % 3]
                    cycle = list(range(h, h + length))
                    h += length
                    ins.update(edge(u, cycle[i - 1]) for i, u in enumerate(cycle))
                    for v in cycle:
                        ins.update((v, w) for w in range(h, h + d - 3))
                        h += d - 3
                perm = list(range(h))
                rng.shuffle(perm)
                ins = {edge(perm[u], perm[v]) for u, v in ins}
                degree = Counter(v for e in ins for v in e)
                total = sum(d - degree[v] for v in range(h))
                a = max(d, (total + d - 1) // d)
                order = list(range(a))
                rng.shuffle(order)
                cut = []
                pos = 0
                for v in range(h):
                    for _ in range(d - degree[v]):
                        cut.append((order[pos % a], v))
                        pos += 1
                z = test(h, ins, a, cut)
                assert len(z["guards"]) == copies and not z["moved"]
                outcomes["leaf_rich_hosts"] += 1
    assert (
        outcomes["guarded_odd_cycles"]
        and outcomes["migrations"]
        and outcomes["small_degree_search"]
    )
    assert outcomes["leaf_repairs"] > 0 and outcomes["max_repairs_one_host"] >= 2
    return dict(outcomes, formerly_overloaded=overload, stream_sha256=hsh.hexdigest())


def across(P, Q, es):
    # Explicit small Hall matching by augmenting from the smaller ordinary shore.
    mate = {}

    def augment(u, seen):
        for v in sorted(Q):
            if v in seen or edge(u, v) not in es:
                continue
            seen.add(v)
            if v not in mate or augment(mate[v], seen):
                mate[v] = u
                return True
        return False

    assert all(augment(u, set()) for u in sorted(P))
    return {edge(u, v) for v, u in mate.items()}


def witness_six_blocks(t, copies):
    es, raw = padded_six(t)
    n = 6 * t + 1
    local = set(es)
    parts = [raw[i] for i in (5, 0, 1, 2, 3, 4)]

    def lifted(e, j):
        return tuple(v + j * n for v in e)

    matchings = []
    for i in range(3):
        m = across(parts[3 + i], parts[(i + 1) % 3], local)
        m |= across(parts[3 + (i + 1) % 3], parts[3 + (i + 2) % 3], local)
        matchings.append({lifted(e, j) for j in range(copies) for e in m})
    all_es = {lifted(e, j) for j in range(copies) for e in es}
    if copies > 1:
        # Swap protected--protected edges cyclically. Keep the indexed six-clique in every copy.
        u, v = t - 1, 5 * t + t
        assert edge(u, v) in local
        for j in range(copies):
            all_es.remove(lifted(edge(u, v), j))
            all_es.add(edge(u + n * j, v + n * ((j + 1) % copies)))
    all_parts = [{v + j * n for j in range(copies) for v in p} for p in parts]
    clique = [i * t for i in range(6)]
    assert set(combinations(clique, 2)) <= all_es
    assert all(sum(v in e for e in all_es) == 5 * t for v in range(n * copies))
    for j in range(copies):
        assert sum(u // n == v // n == j for u, v in all_es) > (n // 2) * (5 * t)
    return n * copies, sorted(all_es), all_parts, matchings


def test_weak():
    facts, hh = {}, hashlib.sha256()

    def check(name, n, es, k, word, details):
        d = verify_word(n, es, k, word)
        hh.update(json.dumps([n, es, word], separators=(",", ":")).encode() + b"\n")
        facts[name] = dict(
            n=n, m=len(es), d=d, **{x: y for x, y in details.items() if x != "d"}
        )

    for t in (2, 3, 5, 8):
        n, es, parts, e, base = subdivided_six(t)
        assert len(es) == 5 * t * (n // 2) + 1 and all(
            edge(i * t + 1, j * t + 1) in es for i, j in combinations(range(6), 2)
        )
        w, s = one_exception(n, es, parts, e, base)
        assert all(w[v] == i for i, p in enumerate(parts) for v in p)
        check("six-rank3-" + str(t), n, es, 3, w, s)
    n, es, parts, exc, base = subdivided_six(3)
    chosen = {
        min(set(range(15)) - {col for e, col in base.items() if v in e}) for v in exc
    }
    chosen.update(sorted(set(range(15)) - chosen)[: 3 - len(chosen)])
    base2 = dict(base)
    base2.update({(u + n, v + n): c for (u, v), c in base.items()})
    exceptions = {exc, (exc[0] + n, exc[1] + n)}
    # Keep both excess-one blocks intact. A bridge between their new low-degree vertices
    # can use the same ordinary colour absent at both copies, outside the selected set.
    bridge = (n - 1, 2 * n - 1)
    base2[bridge] = min(
        set(range(15)) - chosen - {c for e, c in base.items() if n - 1 in e}
    )
    both_parts = [p | {v + n for v in p} for p in parts]
    # Globally permute two labels in the second copy to make the bridge proper.
    both_parts[2] = parts[2] | {v + n for v in parts[3]}
    both_parts[3] = parts[3] | {v + n for v in parts[2]}
    combined = sorted(set(base2) | exceptions)
    w, s = matching_extension(2 * n, combined, both_parts, exceptions, base2, chosen, 3)
    assert all(w[v] == i for i, p in enumerate(both_parts) for v in p)
    assert len(es) > 15 * (n // 2)
    check("two-overfull-six-blocks", 2 * n, combined, 3, w, s)
    for k in (4, 7):
        b = 2 * k
        circle = list(range(b))
        base = {}
        parts = []
        for c in range(b - 1):
            for i in range(b // 2):
                pair = edge(circle[i], circle[-1 - i])
                if c == 0:
                    parts.append(set(pair))
                else:
                    base[pair] = c - 1
            circle = [circle[0], circle[-1]] + circle[1:-1]
        u, v = next(iter(base))
        c = base.pop((u, v))
        base[u, b] = c
        clique = [min(p - {u, v}) for p in parts]
        assert all(edge(i, j) in base for i, j in combinations(clique, 2))
        parts[next(i for i, p in enumerate(parts) if u not in p and v not in p)].add(b)
        es = sorted(set(base) | {(v, b)})
        add = 2 if k == 4 else 3
        assert len(es) == (b - 2) * (b // 2) + 1
        w, s = one_exception(b + 1, es, parts, (v, b), base, add)
        assert all(w[x] == i for i, p in enumerate(parts) for x in p)
        check("rank-" + str(k), b + 1, es, add, w, s)
    for t, copies in ((4, 1), (6, 1), (4, 2), (4, 3)):
        n, es, parts, ms = witness_six_blocks(t, copies)
        name = "regular-" + str(t) + "x" + str(copies)
        w = three_matchings(n, es, parts, ms)
        assert w is not None
        check(
            name + "-three-matchings",
            n,
            es,
            3,
            w,
            {"matching_sizes": [len(m) for m in ms]},
        )
        w, s = four_classes(n, es, parts)
        assert w is not None
        check(name + "-four-classes", n, es, 3, w, s)
    # A six-clique plus a double star, keeping a dense odd overfull subgraph of maximum degree.
    n, es, parts, ms = witness_six_blocks(4, 1)
    local = set(es)
    local.remove((0, 20))
    local.add((0, n))
    local.add((n, n + 1))
    local.update((n, n + i) for i in (2, 3))
    local.update((n + 1, n + i) for i in (4, 5))
    parts[0].update((n, n + 4, n + 5))
    parts[1].update((n + 1, n + 2, n + 3))
    # 0 lies in protected part 1; n is in part 0.
    assert len([e for e in local if e[1] < n]) > 20 * (n // 2)
    assert all(
        edge(i * 4 + 1, j * 4 + 1) in local for i, j in combinations(range(6), 2)
    )
    w, s = four_classes(n + 6, sorted(local), parts)
    assert w is not None
    check("dense-six-with-double-star", n + 6, sorted(local), 3, w, s)
    return dict(examples=facts, stream_sha256=hh.hexdigest())


def test_four_barrier():
    left = [{0, 1}, {0, 2}, {1, 2}, {3, 4}]
    right = [{2, 3}, {1, 3}, {0, 4}, {1, 2}]
    lists = left + right
    assert all(not (p & q) for p, q in zip(left, right))
    cube = [(u, 4 + v) for u in range(4) for v in range(4) if u != v]
    assert not any(all(w[u] != w[v] for u, v in cube) for w in product(*lists))
    # Realise all eight pairs as exact ordinary misses, including disjoint markers on each M pair.
    n = 8
    physical = {}
    matching = {(v, 4 + v) for v in range(4)}
    for u, v in cube:
        physical[u, v] = 4 + ((v - 4 - u) % 4)
    for v in range(8):
        for c in sorted(set(range(5)) - lists[v]):
            if v == 4 and c == 0:
                # Reuse an exterior point of vertex 0, with a different edge colour.
                a = 8
            else:
                a = n
                n += 1
            physical[v, a] = c
    for v in range(n):
        star = [c for e, c in physical.items() if v in e]
        assert len(set(star)) == len(star)
        if v < 8:
            assert set(range(8)) - set(star) == lists[v]
    arcs = [(v, n + i, c) for i in range(4) for v in (i, 4 + i) for c in lists[v]]
    for v in range(n + 4):
        star = [c for e, c in physical.items() if v in e] + [
            c for a, b, c in arcs if v in (a, b)
        ]
        assert len(set(star)) == len(star)
    es = sorted(set(physical) | matching)
    A = set(range(8, n))
    w, _ = one_shore(n, es, A, set(range(4)))
    verify_word(n, es, 2, w)
    # Smallest odd overfull tripartite order with a degree-four bipartite core, |A|=1.
    small = sorted((set(product(range(4), range(4, 8))) - {(0, 4)}) | {(0, 8), (4, 8)})
    w, _ = one_shore(9, small, {8}, set(range(4)))
    assert verify_word(9, small, 2, w) == 4 and len(small) == 17 > 16
    # Both auxiliary colours at c, still only two ordinary slots for three requested markers.
    bstar = {1, 2}
    c = 0
    X = {(0, 3)}
    Y = {(1, 5), (2, 6), (0, 7)}
    es2 = {(0, i) for i in (1, 2, 3, 4)} | Y
    assert max(sum(v in e for e in es2) for v in range(8)) == 5
    ordinary = 5 - sum(c in e for e in es2 - X - Y)
    assert ordinary == 2 < 1 + len(bstar)
    return dict(
        cube_lists=[sorted(p) for p in lists],
        list_choices=256,
        realised_n=n,
        realised_d=7,
        overfull_order=9,
        overfull_edges=17,
        two_colour_slots=ordinary,
    )


def fan_equality_cases():
    # Every two of these four edges share an endpoint. The fourth edge is the uncoloured xy.
    cases = [[(0, 2), (1, 2), (1, 2), (0, 1)], [(0, 2), (1, 2), (0, 1), (0, 1)]]
    margins = []
    for es in cases:
        coloured = es[:-1]
        root_missing = 3 - sum(1 in e for e in coloured)
        z = int(sum(2 in e for e in coloured) == 3)
        parallel = coloured.count((0, 1))
        assert root_missing == z + parallel
        assert not any(
            all(
                len({c for e, c in zip(es, word) if v in e}) == sum(v in e for e in es)
                for v in range(3)
            )
            for word in product(range(3), repeat=4)
        )
        margins.append([root_missing, z, parallel])
    return margins

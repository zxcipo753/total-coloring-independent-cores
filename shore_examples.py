from itertools import product
from shore_coloring import (
    degree_two,
    paired_triangle_blocks,
    split_matching_host,
    one_shore,
)


def total_check(n, es, word, d):
    assert len(word) == n + len(es)
    assert all(isinstance(c, int) and 0 <= c <= d + 1 for c in word)
    normalized = [tuple(e) for e in es]
    assert len(set(normalized)) == len(es) and all(
        0 <= u < v < n for u, v in normalized
    )
    stars = [{word[v]} for v in range(n)]
    for (u, v), c in zip(es, word[n:]):
        assert word[u] != word[v] and c not in stars[u] and c not in stars[v]
        stars[u].add(c)
        stars[v].add(c)
    assert max((len(s) - 1 for s in stars), default=0) == d


def check_root_gluing(row):
    # Join three copies of the double-star example through one triangle of A-vertices.
    n, es, base = row["n"], list(map(tuple, row["edges"])), row["colors"]
    d = row["d"]
    A, B, C = map(set, row["parts"])
    core_edges = {e for e in es if not A.intersection(e)}
    isolated = sorted(v for v in B | C if all(v not in e for e in core_edges))
    removed = [(0, v) for v in isolated[:2]]
    local = [base[0]] + [base[n + es.index(e)] for e in removed]
    blocks = []
    graph = set()
    points = []
    for i in range(3):
        new = [i, 3 + (i - 1) % 3, 3 + i]
        perm = dict(zip(local, new))
        perm.update(
            zip(
                sorted(set(range(d + 2)) - set(local)),
                sorted(set(range(d + 2)) - set(new)),
            )
        )
        points.extend(perm[c] for c in base[:n])
        blocks.append(
            {
                (i * n + u, i * n + v): perm[base[n + j]]
                for j, (u, v) in enumerate(es)
                if (u, v) not in removed
            }
        )
        graph.update(blocks[-1])
        # Shared internal edges force the original A to be monochromatic.
        present = set(es) - set(removed)
        for u in A:
            assert any(
                (u, x) in present
                and (u, y) in present
                and (max(A), x) in present
                and (max(A), y) in present
                for x, y in core_edges
            )
        assert len(blocks[-1]) > d * (n // 2)
        if d == 20:
            for u, v in product(range(d + 2, d + 6), range(d + 8, d + 12)):
                assert (
                    sum((a, u) in present and (a, v) in present for a in A) - 15 - 1
                    >= 2
                )
    paint = {e: c for block in blocks for e, c in block.items()}
    for i in range(3):
        e = tuple(sorted((n * i, n * ((i + 1) % 3))))
        graph.add(e)
        paint[e] = 3 + i
    # Exhibit a 3-colouring as well as a 12-total-colouring.
    lab = [
        (i + which) % 3
        for i in range(3)
        for v in range(n)
        for which in [0 if v in A else 1 if v in B else 2]
    ]
    assert all(lab[u] != lab[v] for u, v in graph)
    graph = sorted(graph)
    total_check(3 * n, graph, points + [paint[e] for e in graph], d)
    return len(graph)


def check_examples():
    import json
    from pathlib import Path
    import tripartite_core as trip

    rows = trip.all_witnesses()
    for row in rows:
        total_check(row["n"], row["edges"], row["colors"], row["d"])
    glued = [check_root_gluing(row) for row in rows[:2]]
    assert glued == [312, 1227]
    row = json.loads(Path(__file__).with_name("vertex_palette.json").read_text())
    n, edges, a, b, _ = split_matching_host(6)
    total_check(n, edges, row, 6)
    assert len(set(row[:n])) == 4
    for d in (4, 6, 8, 10, 16, 24, 48):
        n, edges, a, b, _ = split_matching_host(d)
        word, _ = one_shore(n, edges, a, b)
        total_check(n, edges, word, d)
        assert len(set(word[:n])) >= d // 2 + 1
    for t in (3, 4):
        n, edges, a = paired_triangle_blocks(t)
        word, _ = degree_two(n, edges, a)
        total_check(n, edges, word, 6 * t)
    return dict(
        overlapping=[row["n"] for row in rows[:5]],
        glued_edges=glued,
        palette_degree_six=4,
    )


def sharp_palette(m):
    """A (2m+2)-total coloring of S_(2m) using exactly m+1 vertex colors."""
    assert m >= 2
    d = 2 * m
    n, edges, _, _, _ = split_matching_host(d)
    left = list(range(1, d + 1))
    right = list(range(d + 1, 2 * d + 1))
    x, y = d, d + 1
    colors = {
        (u, v): (i + j) % d for i, u in enumerate(left) for j, v in enumerate(right)
    }
    points = [0] + [x] * d + [y] * d
    shift = m if m % 2 else m + 1
    for i in range(m):
        u, v = left[i], right[i]
        diagonal = colors.pop((u, v))
        if i < m - 2:
            other = right[i + shift]
            released = colors[u, other]
            colors[u, other] = y
            points[other] = released
            colors[0, u], colors[0, v] = released, diagonal
        elif i == m - 2:
            colors[0, u], colors[0, v] = y, diagonal
        else:
            colors[0, u], colors[0, v] = diagonal, x
    points[0] = min(set(range(d)) - {color for e, color in colors.items() if 0 in e})
    assert set(colors) == set(edges) and len(set(points)) == m + 1
    total_check(n, edges, points + [colors[e] for e in edges], d)
    return len(set(points))

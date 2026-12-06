"""Construct a total colouring from an independent set with a degree-two complement."""

from collections import defaultdict


def edge(a, b):
    return min(a, b), max(a, b)


def cut_coloring(cut, d):
    colors = {}
    stars = defaultdict(dict)
    palette = set(range(d))
    for a, h in cut:
        ma = palette - stars[a].keys()
        mh = palette - stars[h].keys()
        if ma & mh:
            chosen = min(ma & mh)
        else:
            alpha, beta = min(ma), min(mh)
            v, c = a, beta
            path = []
            while c in stars[v]:
                w = stars[v][c]
                path.append((v, w, c))
                v = w
                c = alpha if c == beta else beta
            assert all(h not in (x, y) for x, y, c in path)
            for x, y, c in path:
                del stars[x][c], stars[y][c]
            for x, y, c in path:
                nc = alpha if c == beta else beta
                stars[x][nc] = y
                stars[y][nc] = x
                colors[edge(x, y)] = nc
            chosen = beta
        stars[a][chosen] = h
        stars[h][chosen] = a
        colors[edge(a, h)] = chosen
    return colors


def walk_components(vertices, adj):
    todo = set(vertices)
    while todo:
        end = [v for v in todo if len(adj[v]) < 2]
        start = min(end) if end else min(todo)
        seq = [start]
        todo.remove(start)
        while True:
            fresh = sorted(adj[seq[-1]] & todo)
            if not fresh:
                break
            seq.append(fresh[0])
            todo.remove(fresh[0])
        yield seq, len(seq) >= 3 and start in adj[seq[-1]]


def path_points(seq, lists):
    out = {}
    last = None
    for v in seq:
        c = min(lists[v] - {last})
        out[v] = c
        last = c
    return out


def even_points(seq, lists):
    pair = {v: set(sorted(lists[v])[:2]) for v in seq}
    for i, v in enumerate(seq):
        extra = pair[v] - pair[seq[i - 1]]
        if extra:
            ordered = seq[i:] + seq[:i]
            pair[v] = {min(extra)}
            return path_points(ordered, pair)
    return path_points(seq, pair)

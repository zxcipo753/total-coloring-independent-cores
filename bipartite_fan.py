"""Construct ordinary total colourings for an independent set plus a bipartite pseudoforest."""

from collections import deque


def edge(a, b):
    return (a, b) if a < b else (b, a)


def matching(left, adj):
    """One-sided bipartite augmentation. Store edges in canonical vertex order."""
    mate = {}
    for root in sorted(left):
        parent = {root: None}
        queue = deque([root])
        end = None
        while queue and end is None:
            u = queue.popleft()
            for v in sorted(adj[u]):
                if v not in mate:
                    end = (u, v)
                    break
                w = mate[v]
                if w not in parent:
                    parent[w] = (u, v)
                    queue.append(w)
        while end is not None:
            u, v = end
            mate[v] = u
            end = parent[u]
    return {edge(u, v) for v, u in mate.items()}


def even_points(cycle, lists):
    pairs = {v: set(sorted(lists[v])[:2]) for v in cycle}
    assert all(len(p) == 2 for p in pairs.values())
    for i, v in enumerate(cycle):
        extra = pairs[v] - pairs[cycle[i - 1]]
        if extra:
            cycle = cycle[i:] + cycle[:i]
            pairs[v] = {min(extra)}
            break
    out = {}
    for i, v in enumerate(cycle):
        out[v] = min(pairs[v] - {out.get(cycle[i - 1])})
    assert out[cycle[0]] != out[cycle[-1]]
    return out


def bipartition(vertices, adj):
    side = {}
    components = []
    for root in sorted(vertices):
        if root in side:
            continue
        todo = [root]
        side[root] = 0
        block = []
        while todo:
            u = todo.pop()
            block.append(u)
            for v in sorted(adj[u]):
                if v not in side:
                    side[v] = 1 - side[u]
                    todo.append(v)
                assert side[v] != side[u]
        components.append(block)
    return side, components


def both_shores(B, C, need, adj):
    first = matching(need & B, adj)
    second = matching(need & C, adj)
    assert len(first) == len(need & B) and len(second) == len(need & C)
    around = {v: set() for v in B | C}
    for u, v in first | second:
        around[u].add(v)
        around[v].add(u)
    answer = set()
    _, blocks = bipartition(B | C, around)
    for block in blocks:
        required = set(block) & need
        for m in (first, second):
            part = {edge(u, v) for u in block for v in around[u] if edge(u, v) in m}
            if required <= {v for e in part for v in e}:
                answer.update(part)
                break
        else:
            raise AssertionError("alternating matching union")
    return answer


class EdgePainting:
    """Edge IDs retain parallel auxiliary markers; every fan hub used here is simple."""

    def __init__(self, n, q):
        self.stars = [{} for _ in range(n)]
        self.palette = set(range(q))
        self.ends = []
        self.colors = []
        self.swaps = 0

    def new(self, x, y):
        self.ends.append((x, y))
        self.colors.append(None)
        return len(self.ends) - 1

    def other(self, e, u):
        x, y = self.ends[e]
        return y if x == u else x

    def put(self, e, c):
        x, y = self.ends[e]
        assert c not in self.stars[x] and c not in self.stars[y]
        self.stars[x][c] = self.stars[y][c] = e
        self.colors[e] = c

    def erase(self, e):
        x, y = self.ends[e]
        c = self.colors[e]
        del self.stars[x][c], self.stars[y][c]
        self.colors[e] = None
        return c

    def mark(self, x, y):
        e = self.new(x, y)
        self.put(e, min(self.palette - self.stars[x].keys() - self.stars[y].keys()))
        return e

    def insert(self, x, y):
        e = self.new(x, y)
        free = self.palette - self.stars[x].keys()

        def fan():
            parent = {y: None}
            spokes = {y: e}
            todo = deque([y])
            while todo:
                u = todo.popleft()
                for c in sorted(self.palette - self.stars[u].keys()):
                    if c in free:
                        return parent, spokes, (u, c)
                    f = self.stars[x][c]
                    w = self.other(f, x)
                    if w not in parent:
                        parent[w] = u
                        spokes[w] = f
                        todo.append(w)
            return parent, spokes, None

        par, sp, finish = fan()
        if finish is None:
            alpha = min(free)
            for beta in sorted(self.palette - free):
                sites = [v for v in par if beta not in self.stars[v]]
                if len(sites) < 2:
                    continue
                for site in sites:
                    path = []
                    u, c = site, alpha
                    while c in self.stars[u]:
                        f = self.stars[u][c]
                        path.append((f, c))
                        u = self.other(f, u)
                        c = beta if c == alpha else alpha
                    if u == x:
                        continue
                    assert all(x not in self.ends[f] for f, c in path)
                    for f, c in path:
                        self.erase(f)
                    for f, c in path:
                        self.put(f, beta if c == alpha else alpha)
                    newpar, newsp, finish = fan()
                    if finish is not None:
                        par, sp = newpar, newsp
                        self.swaps += 1
                        break
                    for f, c in path:
                        self.erase(f)
                    for f, c in path:
                        self.put(f, c)
                if finish is not None:
                    break
        assert finish is not None
        v, c = finish
        while v != y:
            old = self.erase(sp[v])
            self.put(sp[v], c)
            c, v = old, par[v]
        self.put(e, c)
        return e

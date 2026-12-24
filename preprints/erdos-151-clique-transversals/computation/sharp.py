"""Exhaustive certificate for the sharpness of the two local bounds.
The prescribed target k=9 is deliberately independent of H(n).
"""
from itertools import combinations

tips = (0, 1, 2)
others = (3, 4, 5)
base = tips + others
pairs = [(i, j) for i in tips for j in others if i % 3 != j % 3]
core = tuple(range(6, 6 + len(pairs)))
vertices = base + core
edges = {frozenset(e) for e in combinations(base, 2) if e[0] % 3 != e[1] % 3}
for y, (i, j) in zip(core, pairs):
    edges.update([frozenset((i, y)), frozenset((j, y))])


def clique(s):
    return all(frozenset(e) in edges for e in combinations(s, 2))


assert not any(map(clique, combinations(vertices, 4)))
triangles = [frozenset(t) for t in combinations(vertices, 3) if clique(t)]
assert all(any(e <= t for t in triangles) for e in edges)
w = frozenset(tips + core)
k = len(w)
assert [t for t in triangles if t <= w] == [frozenset(tips)]


def safe(s):
    return all(not t <= s for t in triangles)


levels = [sum(safe(frozenset(s)) for s in combinations(vertices, i))
          for i in range(len(vertices)+1)]
assert levels[k-1] > 0 and sum(levels[k:]) == 0
p = [x for x in others if safe(frozenset(core + (x,)))]
contacts = [sum(frozenset((x, y)) in edges for y in core) for x in others]
assert p == list(others) and contacts == [2, 2, 2]
print("n, k, maximal triangles:", len(vertices), k, len(triangles))
print("safe counts by size:", levels)
print("extra vertices:", p, "contacts with core:", contacts)


"""Numerical Ramsey input only. Source of r60.txt:
https://www.ramseygraphs.org/graph/3-13-60-1
A. Nagda, P. Raghavan, A. Thakurta, arXiv:2603.09172 (2026).
"""
from pathlib import Path
from functools import cache


def main():
    rows = Path(__file__).with_name("r60.txt").read_text().split()
    assert len(rows) == 60 and all(len(r) == 60 and set(r) <= set("01") for r in rows)
    g = [int(r[::-1], 2) for r in rows]
    assert all(not (g[u] >> u & 1) for u in range(60))
    for u in range(60):
        for v in range(60):
            assert (g[u] >> v & 1) == (g[v] >> u & 1)
            if g[u] >> v & 1:
                assert not (g[u] & g[v])

    @cache
    def alpha(m):
        if not m:
            return 0
        b = m & -m
        u = b.bit_length()-1
        rest = m ^ b
        return max(alpha(rest), 1+alpha(rest & ~g[u]))

    a = alpha((1 << 60)-1)
    assert a == 12
    print("vertices", len(g), "edges", sum(x.bit_count() for x in g)//2, "triangles 0 alpha", a)
    print("subproblems", alpha.cache_info().currsize)


if __name__ == "__main__":
    main()


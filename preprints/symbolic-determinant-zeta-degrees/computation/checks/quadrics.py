"""Count sums of two products over prime fields and test the two zeta series.

No extension-field code and no dependency on determinants.py. Run without -O.
"""
from itertools import combinations_with_replacement as pairs, product
from fractions import Fraction as F
import json
from pathlib import Path
import sys


def gap(q):
    return q**4 * (q*q - 1) * (q**3 - 1) // 2


def projective(q, d):
    return (q**(d+1) - 1) // (q - 1)


def count(q):
    assert q in (2, 3)
    linear = list(product(range(q), repeat=4))

    # Use base 8 for each coefficient so adding two products causes no carry.
    def pack(v):
        return sum((u % q) << (3*i) for i, u in enumerate(v))

    def times(x, y):
        return pack(x[i]*y[j] + (x[j]*y[i] if i != j else 0)
                    for i, j in pairs(range(4), 2))

    prod = {times(x, y) for x, y in pairs(linear, 2)}
    assert len(prod) == 1 + (q-1)*projective(q, 3)*(projective(q, 3)+1)//2
    lookup = [pack((i >> (3*j)) & 7 for j in range(5)) for i in range(1 << 15)]
    mask = (1 << 15)-1
    represented = {lookup[(x+y) & mask] | (lookup[(x+y) >> 15] << 15)
                   for x, y in pairs(prod, 2)}
    assert 0 in represented and (len(represented)-1) % (q-1) == 0
    n = (len(represented)-1)//(q-1)
    assert n + gap(q) == projective(q, 9)
    # Separate check by finding isotropic lines inside every form.
    # Each line is represented by two reduced row-echelon basis vectors.
    def lines():
        for i, j in pairs(range(4), 2):
            if i == j:
                continue
            free = [(r, t) for r, pivot in enumerate((i, j))
                    for t in range(pivot+1, 4) if t != j]
            for z in product(range(q), repeat=len(free)):
                mat = [[0]*4, [0]*4]
                mat[0][i], mat[1][j] = 1, 1
                for (r, t), u in zip(free, z):
                    mat[r][t] = u
                yield mat

    def evalvec(x):
        return [x[i]*x[j] % q for i, j in pairs(range(4), 2)]

    def on_line(v, line):
        return all(sum(a*b for a, b in zip(v, x)) % q == 0 for x in line)

    constraints = [(evalvec(x), evalvec(y), evalvec([a+b for a,b in zip(x,y)]))
                   for x,y in lines()]
    assert len(constraints) == (q*q+1)*(q*q+q+1)
    for i in range(10):
        for tail in product(range(q), repeat=9-i):
            v = (0,)*i + (1,) + tail
            assert (pack(v) in represented) == any(on_line(v, L) for L in constraints)
    return {"q": q, "products_including_zero": len(prod), "lines": len(constraints),
            "represented": n, "missing": gap(q), "geometric": projective(q, 9)}


def quotient(q, d):
    # E=Z_rep/Z_geom. Compute E from its logarithmic derivative.
    e = [F(1)]
    for i in range(1, d+1):
        e.append(-sum(e[i-j]*gap(q**j) for j in range(1, i+1))/i)
    # Multiplication of truncated series, independently of the recurrence.
    sq = [sum(e[j]*e[k-j] for j in range(k+1)) for k in range(d+1)]
    for k in range(d+1):
        v = sq[k] - ((q**7+q**6)*sq[k-1] if k >= 1 else 0)
        v += q**13*sq[k-2] if k >= 2 else 0
        assert v == {0: 1, 1: -q**9-q**4, 2: q**13}.get(k, 0)
    return {"q": q, "degree": d, "first": [str(x) for x in e[:4]]}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    data = {"enumeration": [count(q) for q in (2, 3)],
            "quotient": [quotient(q, 40) for q in (2, 3, 4, 5, 7, 8, 9, 11, 25)]}
    print(data["enumeration"])
    print("Squared-ratio checks:", len(data["quotient"]))
    if "--save" in sys.argv:
        Path(__file__).with_suffix(".json").write_bytes((json.dumps(data, indent=2)+"\n").encode())

"""Ehrhart, spanning-tree and Fourier checks for the normalized determinant.
Run normally, without Python's -O. Standard library only.
"""
from fractions import Fraction as F
import itertools
import json
from math import comb, exp, factorial as fac, log, pi
from pathlib import Path
import sys


def count(m, t):
    # Integral edge weights, row and column sums t. Sum over aggregate cells.
    diag = [comb(k+m*m-1, m*m-1) for k in range(t+1)]
    off = [comb(k+m*m-3, m*m-3) for k in range(t+1)]
    if m == 2:
        return sum((diag[k]*off[t-k])**2 for k in range(t+1))
    assert m == 3
    acc = 0
    for a in range(t+1):
        for b in range(t-a+1):
            A = diag[a]*off[b]*off[t-a-b]
            for c in range(t-a+1):
                B = A*off[c]*off[t-a-c]
                for d in range(max(0, t-a-b-c), min(t-c, t-b)+1):
                    acc += B*diag[d]*off[t-c-d]*off[t-b-d]*diag[a+b+c+d-t]
    return acc


def ehrhart(m):
    s = (m*m-1)**2
    h = m**3-2*m+2
    values = [count(m, k) for k in range(s+2)]
    assert values[0] == 1
    assert values[1] == sum((m*m)**p*(m*m-2)**(m-p) for perm in
                            itertools.permutations(range(m))
                            for p in [sum(i == j for i, j in enumerate(perm))])
    hvec = [sum((-1)**j*comb(s+1, j)*values[i-j] for j in range(i+1))
            for i in range(s+2)]
    assert all(v >= 0 for v in hvec)
    assert hvec[s+2-h:] == [0]*h
    hvec = hvec[:s+2-h]
    assert hvec == hvec[::-1]
    dif = values
    for _ in range(s):
        dif = [b-a for a, b in zip(dif, dif[1:])]
    volume = sum(hvec)
    assert dif == [volume, volume]
    if m == 2:
        assert volume == 40
    row_bound = fac(s)//(fac(h-m)*fac(h-1)**(m-1))
    assert 2*fac(m) <= volume < row_bound
    return {"m": m, "s": s, "h": h, "normalized_volume": volume,
            "degree_bound": volume//(2*fac(m)), "row_only": row_bound,
            "ratio_to_leading": exp(log(volume)-(s+1)*log(m)+(m-1)*log(2*pi*h)),
            "h_star": hvec}


def inverse_and_det(M):
    d = len(M)
    a = [list(map(F, row)) + [F(int(i == j)) for j in range(d)]
         for i, row in enumerate(M)]
    det = F(1)
    for i in range(d):
        v = a[i][i]
        assert v > 0
        det *= v
        a[i] = [x/v for x in a[i]]
        for j in range(d):
            if j != i:
                v = a[j][i]
                a[j] = [x-v*y for x,y in zip(a[j], a[i])]
    return [r[d:] for r in a], det


def correction(m):
    d = 2*m-1
    h = m**3-2*m+2
    cells = [(i, j, m*m-2+2*(i==j)) for i in range(m) for j in range(m)]
    nodes = [(i, m+j) if j != m-1 else (i,) for i,j,n in cells]
    H = [[0]*d for _ in range(d)]
    for (_,_,n), edge in zip(cells, nodes):
        for a,b in itertools.product(edge, repeat=2):
            H[a][b] += n
    J, det = inverse_and_det(H)
    assert det*m == h*(h*h-4)**(m-1)
    P = [[sum(J[a][b] for a in x for b in y) for y in nodes] for x in nodes]
    w = [n for i,j,n in cells]
    I = range(len(cells))
    diag = [P[i][i] for i in I]
    assert sum(x*y for x,y in zip(w, diag)) == d
    assert all(sum(w[j]*P[i][j] for j in I) == 1 for i in I)
    assert all(sum(w[j]*P[i][j]**2 for j in I) == diag[i] for i in I)
    A = sum(w[i]*diag[i]**2 for i in I)
    B = sum(w[i]*w[j]*diag[i]*diag[j]*P[i][j] for i in I for j in I)
    C = sum(w[i]*w[j]*P[i][j]**3 for i in I for j in I)
    coeff = 3*A/4 - B/2 - C/3
    return {"m": m, "trees": int(det), "gram_correction": str(coeff),
            "scaled_ABC": [round(float(m*m*u), 7) for u in (A, B, C)],
            "scaled_correction": round(float(m*m*coeff), 7)}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    exact = []
    for m in (2, 3):
        result = ehrhart(m)
        exact.append(result)
        print({k:v for k,v in result.items() if k != "h_star"}, flush=True)
    tests = [correction(m) for m in (2, 3, 4, 5, 6, 8, 10, 12)]
    print([(r["m"], r["scaled_ABC"], r["scaled_correction"]) for r in tests])
    if "--save" in sys.argv:
        Path(__file__).with_suffix(".json").write_bytes(
            (json.dumps({"ehrhart": exact, "correction": tests}, indent=2)+"\n").encode())

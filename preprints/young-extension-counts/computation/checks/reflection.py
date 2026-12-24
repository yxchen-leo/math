"""Finite exact polynomial-identity check for the fifth-moment equation.

Shifted Schur functions of sizes <= 10 restrict to an invertible triangular
matrix on the partitions of sizes <= 10. The input ring has wt(C_j)=j+1.
Once the weight proof in the manuscript is used, this is a determining set.
"""
from fractions import Fraction as Q
from math import comb
from roundtrip import parts, raw
from pfaffian import series


def contents(lam, last):
    v = [h-i for i, row in enumerate(lam) for h in range(row)]
    return [sum(x**j for x in v) for j in range(last+1)]


def trial_p(c):
    return [0]+[sum(comb(j, h)*Q(c[j-h], 2**(h-1)) for h in range(1, j+1, 2))
                for j in range(1, len(c)+1)]


def phi(b, n):
    return b[10]-(n-45)*b[9]


def test(lam):
    c = contents(lam, 9)
    n, j, s, u = c[:4]
    y = phi(raw(lam, 10), n)
    delta = (4*n+82)*j-2*u
    c[3] += delta
    c[6] += 16*j*delta
    for i in (None, 5, 7, 8, 9):
        t = c[:]
        if i is not None:
            t[i] += 1
        z = phi(series(trial_p(t)), n)-y
        assert z == 4*j*((-6*s+3*n*n+265*n+15666)*delta-90*int(i == 5)), (lam, i)


if __name__ == "__main__":
    size = 0
    for n in range(11):
        for lam in parts(n):
            test(lam)
            size += 1
    print("Determining-set identity verified:", size, "partitions,", 5*size, "exact evaluations.")

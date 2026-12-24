"""Recover at most two oriented shapes from Z_1,...,Z_(4L).

This module does not enumerate partitions. Use a Durfee bound L, or
L = floor(sqrt(n)). Validation always includes the entire input prefix.
"""
from fractions import Fraction as Q
from math import isqrt
from pfaffian import eval_z, logarithm, power_sums, series


def sqrt_q(q):
    q = Q(q)
    if q < 0:
        return None
    a, b = isqrt(q.numerator), isqrt(q.denominator)
    return Q(a, b) if a*a == q.numerator and b*b == q.denominator else None


def plausible(x, j, n):
    return (Q(x) * 2**j).denominator == 1 and abs(x) <= n**j


def mixed(r, s):
    m = Q(r*r, 2)+s*s+3*s+r+2
    if s == r+2:
        m += Q((r+1)*(r*r+3*r+1), 24)
    return m


def power_candidates(z, n, limit):
    """Candidates for moments through the Padé cutoff."""
    length = 4*limit
    assert len(z) > length
    p = [0]*(length+1)
    odd = 1
    for r in range(2, 2*limit+1, 2):
        while odd < 2*r:
            p[odd] = z[odd]-eval_z(p, odd)
            if not plausible(p[odd], odd, n):
                return
            odd += 2
        root = sqrt_q(z[2*r]-eval_z(p, 2*r))
        if root is None or not plausible(root, r, n):
            return
        if root:
            p[r] = root
            break
    else:
        yield p
        return
    if r == 2*limit:
        yield p
        return
    # Z_(2r+1) has no contribution from the next even unknown.
    p[odd] = z[odd]-eval_z(p, odd)
    if not plausible(p[odd], odd, n):
        return
    states = [p]
    for s in range(r+2, 2*limit+1, 2):
        k = r+s+2
        next_states = []
        for p in states:
            base = logarithm(series(p, k))
            offset = z[k-1]-base[k-1]
            rhs = z[k]-base[k]+Q(k*k, 2)*offset
            diag = int(s == r+2)
            lin = k*(mixed(r, s)-diag*n-k*(k-1))*p[r]
            if diag:
                disc = sqrt_q(lin*lin+4*rhs)
                if disc is None:
                    continue
                roots = {(-lin+disc)/2, (-lin-disc)/2}
            else:
                assert lin != 0
                roots = {rhs/lin}
            for value in sorted(roots):
                y = offset+2*(k-1)*p[r]*value
                if plausible(value, s, n) and plausible(y, k-1, n):
                    v = p[:]
                    v[s], v[k-1] = value, y
                    next_states.append(v)
        states = next_states
        if not states:
            break
    assert len(states) <= 2
    yield from states


def solve_unique(matrix):
    """Exact square system, returning None for a singular matrix."""
    a = [list(map(Q, row)) for row in matrix]
    for j in range(len(a)):
        i = next((i for i in range(j, len(a)) if a[i][j]), None)
        if i is None:
            return None
        a[i], a[j] = a[j], a[i]
        lead = a[j][j]
        a[j] = [x/lead for x in a[j]]
        for i, row in enumerate(a):
            if i != j and row[j]:
                a[i] = [x-row[j]*y for x, y in zip(row, a[j])]
    return [row[-1] for row in a]


def root_indices(coeff, sign, n):
    """Find simple roots of the monic polynomial with descending coefficients."""
    roots = []
    for i in range(n):
        x = sign*Q(2*i+1, 2)
        v = 1
        for c in coeff[1:]:
            v = x*v+c
        if not v:
            roots.append(i)
    return roots[::-1] if len(roots) == len(coeff)-1 else None


def diagram(p, n, limit):
    h = [1]
    for i in range(1, 2*limit+1):
        h.append(-Q(sum(p[j]*h[i-j] for j in range(1, i+1)), i))
    for d in range(1, limit+1):
        x = solve_unique([[h[i-j] for j in range(1, d+1)]+[-h[i]]
                          for i in range(d+1, 2*d+1)])
        if x is None:
            continue
        den = [1]+x
        full = [sum(den[j]*h[i-j] for j in range(min(i, d)+1))
                for i in range(2*limit+1)]
        if any(full[d+1:]):
            continue
        a = root_indices(full[:d+1], 1, n)
        b = root_indices(den, -1, n)
        if a is None or b is None:
            return None
        top = [x+i+1 for i, x in enumerate(a)]
        bottom = [sum(x+i >= j for i, x in enumerate(b)) for j in range(d, b[0]+1)]
        lam = tuple(top+bottom)
        if sum(lam) == n and power_sums(lam, 2*limit) == p[:2*limit+1]:
            return lam
    return None


def recover(z, limit=None):
    """Return the canonical shapes satisfying the whole given Z-prefix."""
    if len(z) <= 1:
        raise ValueError("supply at least the size Z_1")
    n = int(z[1])
    if n < 0 or n != z[1]:
        return []
    if not n:
        return [()] if not any(z) else []
    limit = min(isqrt(n), limit) if limit is not None else isqrt(n)
    if len(z) <= 4*limit:
        raise ValueError("need Z_1 through Z_(4L), preceded by 0")
    out = []
    for p in power_candidates(z, n, limit):
        lam = diagram(p, n, limit)
        if lam is None:
            continue
        if logarithm(series(power_sums(lam, len(z)-1))) == list(z):
            out.append(lam)
    return sorted(set(out))


if __name__ == "__main__":
    example = (6, 4, 4, 2, 1)
    z = logarithm(series(power_sums(example, 4*isqrt(sum(example)))))
    print("Input Z =", z[1:])
    print("Oriented candidates =", recover(z))

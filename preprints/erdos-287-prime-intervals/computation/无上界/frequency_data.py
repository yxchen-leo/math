"""The pi/2 lower bound on every integer N in [199, 10^12].

For large windows this uses only guaranteed prime partners from the
prefix table. Small windows are covered by exact rational inequalities
for all prime factors, including multiplicities.
"""
from fractions import Fraction as Q
from functools import cache
from math import prod
from smooth_bins import HERE, LAST, anchors, parse
from frequency import pi_bounds, wplus, up

LOW = Q('1.57079632')
HIGH = Q('1.57079633')
L2 = Q('0.693147')
H2 = Q('0.693148')
CL = Q('0.659')
CH = Q('0.661')
M = 256
DEG = 10**14


def spf(n):
    table = list(range(n+1))
    for d in range(2,n+1):
        if table[d] == d:
            for j in range(d*d,n+1,d):
                if table[j] == j:
                    table[j] = d
    return table


def constants(table):
    a,b = pi_bounds()
    assert LOW < a/2 < b/2 < HIGH
    # ln(2) = 2 atanh(1/3). Use the geometric tail bound.
    n = 9
    low = sum(Q(2,(2*i+1)*3**(2*i+1)) for i in range(n))
    assert L2 < low and low + Q(9,4*3**(2*n+1)) < H2
    u = 1000
    partial = prod(1-Q(1,(p-1)**2) for p in range(3,u+1) if table[p] == p)
    assert CL < partial*(1-Q(1,u-1)) < partial < CH


@cache
def logfloor(n):
    return (n**M).bit_length()-1


def wlower(v):
    # Alternating Taylor lower sum through degree 8.
    r = v*v
    assert 0 <= v <= HIGH
    return r*(1-r/12+r*r/360-r**3/20160)


def scale(a,b):
    return (Q(logfloor(a), M)*L2)**2/(b*CH*HIGH**2)


def large_windows(prefix):
    a,cols = anchors(LAST)
    assert list(prefix) == cols
    mins = []
    for i,j in zip(a,a[1:]):
        if i < 10**4:
            continue
        count = prefix[i][0]-prefix[j//2][0]
        assert count > 0
        # A prime partner in (N/2,N] has p >= N and hence
        # log p / log(2N) >= log i / log(2i).
        u = Q(logfloor(i), logfloor(i)+M)
        lower = scale(i,j)*count*wlower(LOW*u)
        mins.append((lower,i,j))
    assert mins[0][1] == 10**4 and mins[-1][2] == LAST
    low,i,j = min(mins)
    print('Large windows',len(mins),i,j,'lower x 10^6',int(10**6*low))
    assert low > Q('0.5')


def small_windows(table,prefix):
    pairs = []
    for q in range(2,10**4+1):
        if table[q] != q:
            continue
        f = []
        p = 2*q-1
        while p > 1:
            f.append(table[p])
            p //= table[p]
        assert prod(f) == 2*q-1
        pairs.append((q,f))
    assert sum(len(f)==1 for q,f in pairs) == prefix[10**4][0]

    def lower(a,b):
        wide = logfloor(2*b)+1
        # Rounding down each term keeps the common denominator small.
        s = 0
        for q,f in pairs:
            if b<2*q and q<=a:
                term = prod(wlower(LOW*logfloor(r)/wide) for r in f)
                s += term.numerator*DEG//term.denominator
        return scale(a,b)*s/DEG

    pieces = []
    def split(a,b):
        v = lower(a,b)
        if v > Q(1,2):
            pieces.append((v,a,b))
            return
        assert b > a, (a,b,v)
        m = (a+b)//2
        split(a,m)
        split(m+1,b)
    split(199,10**4)
    assert pieces[0][1]==199 and pieces[-1][2]==10**4
    assert all(e[2]+1==f[1] for e,f in zip(pieces,pieces[1:]))
    low,i,j = min(pieces)
    print('Small windows',len(pieces),i,j,'lower x 10^6',int(10**6*low))

    n = 198
    s = 0
    for q,f in pairs:
        if n<2*q and q<=n:
            t = prod(wplus(HIGH*min(1,Q(logfloor(r)+1,logfloor(2*n)))) for r in f)
            s += up(t,DEG)
    v = ((logfloor(n)+1)*H2/M)**2*s/(n*CL*LOW**2*DEG)
    print('N = 198, upper x 10^6',up(v,10**6))
    assert v < Q('.48')


def main():
    if not __debug__:
        raise ValueError('Assertions are required')
    table = spf(20000)
    constants(table)
    prefix = parse((HERE/'smooth_bins.csv').read_text('ascii').splitlines())
    large_windows(prefix)
    small_windows(table,prefix)


if __name__ == '__main__':
    main()

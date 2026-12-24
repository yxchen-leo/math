"""Exact finite decimal distributions. No floating point in these functions."""
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction


def central_distribution(k, width, scale):
    """Return floors of probabilities times scale and a ceiling for the tail."""
    mid = 9*k//2
    assert k % 2 == 0 and width < mid
    p = [0]*12
    p[0] = 1
    s = 0
    denominator = 10**k
    vals = []
    for i in range(1, mid+1):
        u = ((k+i-1)*p[(i-1) % 12]+(i-10-10*k)*p[(i-10) % 12]
             +(9*k-i+11)*p[(i-11) % 12])
        c, r = divmod(u, i)
        assert not r and c > 0
        p[i % 12] = c
        if i >= mid-width:
            vals.append(c*scale//denominator)
            s += c*(1 if i == mid else 2)
    assert s <= denominator
    return vals[::-1], (scale*(denominator-s)+denominator-1)//denominator


@lru_cache(maxsize=None)
def free(k):
    a = [1]
    for _ in range(k):
        b = [0]*(len(a)+9)
        for j,c in enumerate(a):
            for t in range(10):
                b[j+t] += c
        a=b
    return a


@lru_cache(maxsize=None)
def constrained(q, k):
    """Counts by digit sum among k-digit blocks divisible by q**k."""
    curr = {(0, 0):1}
    for i in range(k):
        nxt = defaultdict(int)
        # State r is (the low i digits)/q^i modulo q^(k-i).
        mod = q**(k-i)
        t = (10//q)**i
        for (r, s), count in curr.items():
            for a in range(10):
                new = (r+a*t) % mod
                if new % q == 0:
                    nxt[new//q,s+a] += count
        curr = nxt
    ans = [curr[0,i] if (0,i) in curr else 0 for i in range(9*k+1)]
    assert sum(ans) == (10//q)**k
    return ans


def conv(a,b):
    out = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                out[i+j] += x*y
    return out


@lru_cache(maxsize=None)
def divisible(a,b):
    """15 digits, with divisibility by 2^a*5^b imposed."""
    if a>15 or b>7:
        return [0]*136
    q = 2 if a>b else 5
    result = conv(free(15-max(a,b)), constrained(q,abs(a-b)))
    assert sum(result)*2**a*5**b == 10**15
    return result+[0]*(136-len(result))


def atoms():
    """Law of Z multiplied by atom size times 10^15 for uniform high digits."""
    table = {}
    for a in range(16):
        for b in range(8):
            ll=[x-y-z+w for x,y,z,w in zip(divisible(a,b),divisible(a+1,b),
                                          divisible(a,b+1),divisible(a+1,b+1))]
            assert min(ll)>=0 and sum(ll)>0
            table[a,b] = conv(ll, free(15))[::-1]
    assert sum(sum(a) for a in table.values())==10**30
    return table


if __name__=="__main__":
    for k,r in [(7128,1800),(7098,1935)]:
        v,t = central_distribution(k,r,10**24)
        print("digits, peak, endpoint, tail (units 10^-24)",k,v[0],v[-1],t)
    A = atoms()
    for j in range(1,5):
        print("negative moments",j,
              max(Fraction(sum(n*max(0,135-i)**j for i,n in enumerate(row)), sum(row))
                  for row in A.values()))

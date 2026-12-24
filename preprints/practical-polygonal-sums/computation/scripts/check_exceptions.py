"""Reject every possible representation of each listed exception from first principles."""
from __future__ import annotations

from collections import Counter
from functools import cache
from math import isqrt
from pathlib import Path
from hashlib import sha256

ROOT = Path(__file__).resolve().parents[1]
ORDERS = (5,6,7,8,9,10,11,13,14,15,17,18)

def require(test, msg):
    if not test:
        raise ValueError(msg)

def rows(path):
    data = path.read_text(encoding="ascii").splitlines()
    require(data[:1] == ["s,n"], path.name)
    pairs = []
    for row in data[1:]:
        s, n = (int(z) for z in row.split(","))
        require(s in ORDERS and 0 < n <= 10**10, (s,n))
        pairs.append((s,n))
    return pairs

@cache
def gap(v):
    """Find a target below v that is not a sum of distinct divisors of v."""
    low, high = [], []
    for d in range(1, isqrt(v)+1):
        if v % d == 0:
            low.append(d)
            if d*d < v:
                high.append(v//d)
    divisors = low + high[::-1]
    # At the first jump, all smaller divisors together fall short by one,
    # while every remaining divisor is too large on its own.
    target = 1
    for d in divisors:
        if d > target:
            require(target < v and sum(a for a in divisors if a <= target) < target,
                    ("bad witness",v,target))
            return target
        target += d
    raise ValueError(("practical remainder",v))

def main():
    items = rows(ROOT / "verification" / "exceptions.csv")
    require(items == sorted(set(items)), "order or uniqueness error")
    cnt = Counter()
    digest = sha256()
    for s,n in items:
        # P_s(t) = ((s-2)t^2 - (s-4)t)/2.  Use P_s(t) <= n-1
        # to obtain the last admissible t by integer square root.
        A,B = s-2,s-4
        tmax = (isqrt(B*B + 8*A*(n-1)) + B)//(2*A)
        require((A*(tmax+1)-B)*(tmax+1) >= 2*n, (s,n,tmax))
        for t in range(tmax+1):
            z = (A*t-B)*t
            require(z%2 == 0 and 0 <= z < 2*n, (s,n,t))
            v = n-z//2
            y = gap(v)
            digest.update(f"{s},{n},{t},{v},{y}\n".encode("ascii"))
            cnt[s] += 1
    require(set(cnt)==set(ORDERS), "missing order")
    print(f"exceptions={len(items)} attempts={sum(cnt.values())} distinct={gap.cache_info().currsize}")
    print("sha256(s,n,t,v,gap)="+digest.hexdigest())
    for s in ORDERS:
        print(f"s={s} attempts={cnt[s]}")

if __name__ == "__main__":
    main()

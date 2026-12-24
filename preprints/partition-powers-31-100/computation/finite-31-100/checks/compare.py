"""Check the public table independently using Euler's pentagonal number recurrence."""
import json
from hashlib import sha256
from math import isqrt
from pathlib import Path
import re


def pentagonal(n):
    vals = [1]
    for i in range(1,n+1):
        tot = 0
        for j in range(1, i+1):
            left = j*(3*j-1)//2
            if left > i:
                break
            right = left+j
            t = vals[i-left] + (vals[i-right] if right <= i else 0)
            tot += t if j%2 else -t
        vals.append(tot)
    return vals


def main():
    base = Path(__file__).resolve().parents[1]
    source = base/'proofs/mo-315828.R1.H2.R1.H1.lean'
    if not source.is_file():
        source = base/'lean'/source.name
    data = source.read_bytes()
    assert sha256(data).hexdigest() == 'df4ad4bb162b43ba7a9173771c20ae67579e7800474b615276dd59e675742e0d'
    table = data.decode().split('def rowData :',1)[1].split('set_option',1)[0]
    rows = [tuple(map(int,t)) for t in re.findall(r'\((\d+), (\d+)\)',table)]
    assert len(rows) == 70
    expected = pentagonal(100)
    r = 2**102
    pack = r**100
    for i in range(1,101):
        d = r**i
        pack = pack*d//(d-1)
    for i in range(100,-1,-1):
        pack, m = divmod(pack,r)
        assert m == expected[i]
        if i < 31:
            continue
        p,t = rows[100-i]
        assert p >= 2 and isqrt(p) <= t+1
        assert all(p%u for u in range(2,isqrt(p)+1))
        assert m%p==0 and m%(p*p)!=0
    assert pack == 0
    print('101 digits agree, 70 prime divisors of multiplicity one checked')
    print('p(31) =',expected[31], 'p(100) =',expected[100])


if __name__ == '__main__':
    main()

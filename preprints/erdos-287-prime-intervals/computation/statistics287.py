"""Exact sieve counts. Only the displayed normalizations use floating point."""
import csv
from math import isqrt, log
from pathlib import Path


def prime_table(n):
    ok = bytearray(b"\1") * (n+1)
    ok[:2] = b"\0\0"
    for r in range(2, isqrt(n)+1):
        if ok[r]:
            ok[r*r::r] = bytes((n-r*r)//r+1)
    return ok


def signed_counts(n, prime):
    """Rough m and p live in [1,2n]. For nonsquares the repeated factors
    must still be counted with multiplicity. The trial table only needs
    primes through floor(sqrt(2n)).
    """
    factors = [r for r in range(2, isqrt(2*n)+1) if prime[r]]
    small = [r for r in factors if r**50 <= n**9]
    rest = factors[len(small):]
    low = n//2 + 1
    size = n-low+1
    ok = bytearray(b"\1") * size
    for r in small:
        i = (-low) % r
        ok[i::r] = bytes((size+r-1-i)//r)
        if r != 2:
            i = ((r+1)//2-low) % r
            ok[i::r] = bytes((size+r-1-i)//r)

    def odd(t):
        if prime[t]:
            return True
        for r in rest:
            if t % r == 0:
                return not odd(t//r)
        raise AssertionError("unfactored rough composite")

    x = y = z = b = hits = 0
    i = ok.find(1)
    while i >= 0:
        m = low+i
        p = 2*m-1
        neg = odd(m)
        if prime[p]:
            x += 1
            b += 1 - 2*neg
            hits += prime[m]
        if not prime[m] and neg:
            y += 1
            negp = odd(p)
            z += negp and not prime[p]
            b -= 1 - 2*negp
        i = ok.find(1, i+1)
    if x-y-b != 2*(hits-z):
        raise AssertionError("signed count failed")
    return x, y, z, b, hits


def main():
    prime = prime_table(2*10**8)
    records, last, holes, q = [], 0, [], []
    for n in [10**k for k in range(3, 9)]:
        q.extend(v for v in range(last+1, n+1) if prime[v] and prime[2*v-1])
        if not last:
            holes = [(2*a,t-1) for a,t in zip(q,q[1:]) if t>2*a]
        last = n
        band = [v for v in q if v > n//2]
        if any(t>2*a for a,t in zip(q,q[1:]) if a>=79):
            raise AssertionError("new exceptional interval")
        longest, left, right = max((t-a,a,t) for a,t in zip(band,band[1:]))
        x,y,z,b,hits = signed_counts(n, prime)
        if hits != len(band):
            raise AssertionError("disagreement on the pair count")
        area = 0.6601618158468696*n/log(n)**2
        mean = (band[-1]-band[0])/(len(band)-1)
        records.append((n,len(q),hits,f"{mean:.3f}",longest,left,right,
                        x,y,z,b,f"{hits/area:.6f}",f"{(x-y)/area:.6f}",f"{b/area:.6f}"))
        print(*records[-1], flush=True)
    a,t = max(((a,t) for a,t in zip(q,q[1:]) if a>=79),key=lambda pair:pair[1]/pair[0])
    if any(y*a>x*t for x,y in zip(q,q[1:]) if x>=79):
        raise AssertionError("ratio maximum failed cross-multiplication check")
    print("Largest ratio after 79:", t, "/", a)
    print("Uncovered intervals for 2 <= N <= 10^8:",holes)
    with Path(__file__).with_name("statistics.csv").open("w",encoding="ascii",newline="") as f:
        out = csv.writer(f,lineterminator="\n")
        out.writerow("N,total_q,window_pairs,mean_gap,max_gap,left_q,right_q,X,Y,Z,bias,pairs_over_A,diff_over_A,bias_over_A".split(","))
        out.writerows(records)


if __name__ == "__main__":
    main()

"""Exact angular volumes by closure under the four wall reflections.

See 延拓与九个有理值.md for the justification. The group is enumerated as
integer matrices over Z[w] with w²=r+w*s. There is no trigonometric or
floating-point evaluation in the certificate.
"""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import chain

# b/pi, c = 2cos b, minimal equation for w, expected group size.
# c is the indicated affine expression h+k*w.
data = [
    (Q(1,5),  (0,1), (1,1), 14400),
    (Q(1,4),  (0,1), (2,0), 384),
    (Q(1,3),  (1,0), (2,0), 120),
    (Q(2,5), (-1,1), (1,1), 14400),
    (Q(1,2),  (0,0), (2,0), 48),
    (Q(3,5), (1,-1), (1,1), 14400),
    (Q(2,3), (-1,0), (2,0), 120),
    (Q(3,4), (0,-1), (2,0), 384),
    (Q(4,5), (0,-1), (1,1), 14400),
]


def run(u, coeff, eq, order):
    h,k = coeff
    r,s = eq
    # Each row (a0,a1,a2,a3,b0,b1,b2,b3) acts as sum_j (a_j+w*b_j)y_j.
    one = tuple(tuple(int(i == j) for j in range(8)) for i in range(4))

    def add(t,v):
        return tuple(x+y for x,y in zip(t,v))

    def mul_c(v):
        # (h+kw)(a+bw) = ha+krb + w(ka+(h+ks)b).
        return (tuple(h*a+k*r*b for a,b in zip(v[:4],v[4:])) +
                tuple(k*a+(h+k*s)*b for a,b in zip(v[:4],v[4:])))

    def reflect(m,i):
        out = list(m)
        out[i] = tuple(-x for x in m[i])
        for j in (i-1,i+1):
            if 0 <= j < 4:
                out[j] = add(m[j],mul_c(m[i]) if i+j == 1 else m[i])
        return tuple(out)

    group = [one]
    seen = {one}
    digest = sha256()
    for m in group:  # The iterator includes newly discovered elements.
        digest.update((",".join(map(str,chain.from_iterable(m)))+"\n").encode())
        for j in range(4):
            nxt = reflect(m,j)
            if nxt not in seen:
                seen.add(nxt)
                group.append(nxt)
                if len(group)>order:
                    raise ValueError("too many matrices")
    if len(group)!=order:
        raise ValueError("wrong order")

    def sign(row):
        # Take y=(1,x,x²,x³), x positive and sufficiently small.
        # The lowest nonzero coefficient determines the sign.
        for a,b in zip(row[:4],row[4:]):
            if a == b == 0:
                continue
            # 2(a+bw)=A+b*sqrt(s*s+4*r), where w is the positive root.
            A,d = 2*a+s*b,s*s+4*r
            if b == 0:
                return A>0
            if b<0:
                return A>0 and A*A>d*b*b
            return A>=0 or A*A<d*b*b
        raise ValueError("a reflection left a zero row")

    count = sum(all(map(sign,m)) for m in group)
    return count, Q(count,order), digest.hexdigest()


def main():
    volumes = {}
    print("b/pi     t     copies   group    g(b)       I(t)   SHA-256 of BFS matrices")
    for u,c,eq,size in data:
        count,v,sha = run(u,c,eq,size)
        volumes[u] = v
        t = 2*u-Q(1,2)
        I = t+Q(1,24)-16*v
        print(f"{str(u):>4} {str(t):>6} {count:8} {size:7} {str(v):>10} {str(I):>10}   {sha}")
    for u,v in volumes.items():
        if v+volumes[1-u] != Q(1,24):
            raise ArithmeticError("supplementary sectors do not agree")
    if volumes[Q(1,4)]!=Q(1,384):
        raise ArithmeticError("incorrect zero value")
    print("Supplementary sectors and the base case agree.")


if __name__ == "__main__":
    main()

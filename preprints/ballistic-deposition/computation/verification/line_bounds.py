"""Two deterministic finite inequalities for nearest-neighbor deposition in dimension one."""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

N = 10
EMPTY = -5
P = 10**7


def canon(a):
    return min(b[i:]+b[:i] for b in (a,a[::-1]) for i,v in enumerate(b) if v == 0)


def lower():
    # Shift the maximum to zero. Positions below -4 are removed.
    S = [canon((0,) + (EMPTY,)*(N-1))]
    index = {S[0]: 0}
    rows = []
    for a in S:
        total = 0
        dest = []
        for i,v in enumerate(a):
            if v == EMPTY:
                continue
            b = list(a)
            b[i] += 1
            for j in ((i-1)%N, (i+1)%N):
                b[j] = max(b[j],v)
            r = max(b)
            total += r
            c = canon(tuple(max(EMPTY,u-r) for u in b))
            if c not in index:
                index[c] = len(S)
                S.append(c)
            dest.append(index[c])
        dest.extend([index[a]]*(N-len(dest)))
        rows.append((total*P,dest))
    assert len(S)==len(rows)==5161

    def drift(p,b):
        v,dest = b
        return v + sum(p[j] for j in dest)

    # Integer iteration only constructs a candidate. Check every inequality afterwards.
    h = [0]*len(S)
    for _ in range(200):
        h = [drift(h,b)//N for b in rows]
    margins = [drift(h,b)-N*h[i]-49*(P//25) for i,b in enumerate(rows)]
    assert min(margins)>0
    print("flat states",len(S),"minimum drift surplus",F(min(margins),P))


def upper():
    q = F(101,72)
    x = (q-1)/(q+1)
    assert 2*(x+x**3/3) > F(25,74)
    S = [(0,)]
    index = {S[0]:0}
    rows = []
    for a in S:
        row = []
        for i,v in enumerate(a):
            b = [None,*a,None]
            b[i+1] += 1
            for k in (-1,1):
                j=i+1+k
                b[j] = v+k if b[j] is None else max(v+k,b[j])
            b = [u for u in b if u is not None]
            if len(b)>7:
                # Drop the lower endpoint. In a tie drop the left endpoint.
                e = 1 if b[0]<=b[-1] else -1
                z = b.pop(0 if e==1 else -1)
                y = b[0 if e==1 else -1]
                w = q**z - q**min(z,y-e) * (1+q**e)/3
                assert w>=0 and z<=0
                row.append((0,w))
            # A pointwise majorant with slopes between -2 and 2.
            b = [max(v-2*abs(i-j) for j,v in enumerate(b)) for i in range(len(b))]
            r = max(b)
            c = tuple(u-r for u in b)
            if c not in index:
                index[c]=len(S)
                S.append(c)
            row.append((index[c],q**r))
        rows.append(row)
    assert len(S)==len(rows)==1642

    # Round every matrix coefficient upward for the final inequalities.
    B=10**9
    rounded = [[(j,-((-B*w.numerator)//w.denominator)) for j,w in row] for row in rows]
    def times(u,i):
        return sum(w*u[j] for j,w in rounded[i])

    u = [P]*len(S)
    for _ in range(180):
        z=[times(u,i)+(8-len(a))*B*u[i] for i,a in enumerate(S)]
        u=[v*P//z[0] for v in z]
    assert min(u)>0
    margins = [(len(a)+1)*u[i]*B-times(u,i) for i,a in enumerate(S)]
    assert min(margins)>0
    print("tilted states",len(S),"minimum surplus",F(min(margins),P*B))
    print("strict separation 1/log(101/72) < 1 + 49/25")


if __name__ == "__main__":
    lower()
    upper()

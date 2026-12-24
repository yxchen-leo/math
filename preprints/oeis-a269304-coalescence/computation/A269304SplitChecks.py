"""Exact polynomial data for A269304. Input design uses ideal
Prouhet--Tarry--Escott identities. All entries are verified below from scratch.
No conjecture about the unbounded existence of such identities is used.
"""
from fractions import Fraction as F
from math import lcm,prod

def pm(*a):
    return tuple(a)+tuple(-i for i in a)
def signs(*a):
    return tuple(a),tuple(-i for i in a)

DATA = [
    (pm(2),pm(1)),
    signs(-2,-1,3),
    (pm(1,8),pm(4,7)),
    signs(-8,-7,1,5,9),
    (pm(1,11,12),pm(4,9,13)),
    signs(-50,-38,-13,-7,24,33,51),
    (pm(5,14,23,24),pm(2,16,21,25)),
    signs(-98,-82,-58,-34,13,16,69,75,99),
    (pm(99,100,188,301,313),pm(71,131,180,307,308)),
    (pm(151,140,127,86,61,22),pm(148,146,121,94,47,35))]

def product(roots):
    a=[F(1)]
    for r in roots:
        a=[u-v*r for u,v in zip([F(0)]+a,a+[F(0)])]
    return a # constant first

def normalize(A,B):
    n=len(A)
    assert len(B)==n and len(set(A+B))==2*n
    assert all(sum(x**k for x in A)==sum(y**k for y in B) for k in range(1,n)),n
    delta=product(A)[0]-product(B)[0]
    assert delta
    if n%2==0 and delta>0:
        A,B=B,A
        delta=-delta
    choices=[]
    for a in A:
        for b in B:
            k=-(b-a)**n/delta
            if k<=0: continue
            U=[F(x-a,b-a) for x in A if x!=a]
            V=[F(y-a,b-a) for y in B if y!=b]
            E=[k*x for x in product(U)]
            D=[k*x for x in product(V)]
            h=[x-y for x,y in zip(D,E)]
            assert not h.pop() and len(h)==n-1 and h[-1]>0
            assert [F(-1)]+h==D
            assert [x-y for x,y in zip(D,h+[F(0)])]==E
            assert all(u not in (0,1) for u in U+V)
            den=lcm(*(x.denominator for x in E+D+h))
            size=max(max(abs(u),abs(1/u)) for u in U+V)
            choices.append((den,size,a,b,D,E,h,U,V))
    return min(choices)

if __name__=="__main__":
    entries=[normalize(A,B) for A,B in DATA]
    L=lcm(*(c[0] for c in entries))
    bound=max(c[1] for c in entries)
    base=L*(1+int(max(bound,F(2))//L))
    print("common base",base)
    for den,size,a,b,D,E,h,U,V in entries:
        n=len(D)
        print(f"n={n}, origin={a}, one={b}, denominator={den}, height={size}, leading={h[-1]}")
        for i,j in ((1,2),(2,4)):
            for t in (1,4,53):
                s=base**j*t
                m=base**(j-i)
                p=base**i*t-1
                q=s-1
                f=lambda c:sum(x*s**k for k,x in enumerate(c))
                c,d,r=m*f(E),f(D),m*f(h)
                assert all(x.denominator==1 and x>0 for x in (c,d,r))
                assert c+m==q*r and c+r==m*d and d+1==(p+1)*r
                assert (p+1)*c+1==q*d and (q+1)*d==(p+1)*(c+r)
        print("h(s) coefficients low first:",*(str(v) for v in h))

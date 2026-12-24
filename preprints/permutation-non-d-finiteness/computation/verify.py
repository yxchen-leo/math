"""Independent finite checks accompanying Proof.md. The infinite theorem is proved in the text.
Uses Python 3.10+ and no external packages.
"""
from collections import defaultdict
from itertools import permutations
from math import comb

def check(p):
    if not p:
        raise ArithmeticError("cross-check failed")

def histories(N):
    # A state is trailing singletons, last nonsingleton block size,
    # total size to the left. Pops may follow only a bypass or a pop.
    free={(0,0,0):1}
    pushed={}
    for n in range(N+1):
        closed=defaultdict(int,free)
        for size in range(n,0,-1):
            for b in [0]+list(range(2,size+1)):
                for a in range(size-b+1) if b else [size]:
                    c=size-a-b
                    h=closed.get((a,b,c),0)
                    if h:
                        if c:closed[a,b,c-1]+=h
                        else:closed[size-1,0,0]+=h
        for key,h in pushed.items():closed[key]+=h
        yield dict(closed)
        free=closed
        pushed=defaultdict(int)
        for (a,b,c),h in closed.items():
            pushed[a+1,b,c]+=h
            for j in range(1,a+1):
                pushed[0,j+1,a+b+c-j]+=h

def avoids(p):
    # Direct test of the original (uncomplemented) patterns.
    n=len(p)
    for j in range(3,n):
        for i in range(j-2):
            if sum(p[i]<x<p[j] for x in p[i+1:j])>=2:
                return False
    return True

def parity(v):
    # Polynomials over F_2 encoded by bits. Work modulo w^(len(v)).
    m=len(v)
    mask=(1<<m)-1
    def times(a,b):
        y=0
        while a:
            bit=a&-a
            y^=b<<(bit.bit_length()-1)
            a-=bit
        return y&mask
    def inv(a):
        check(a&1)
        v=1
        for j in range(1,m):
            if times(a,v)&(1<<j):
                v|=1<<j
        return v
    I=sum((sum(comb(i+j-1,i-j)*v[j] for j in range(1,i+1))%2)<<i
          for i in range(1,m)) | 1
    oneplusQ=1^4
    Y0=(oneplusQ^times(1^2,I))
    check(Y0%8==0)
    Y0>>=3
    a=times(2,inv(1^16))
    tail=1
    for j in range(m//4+1,0,-1):
        c=times(1<<(4*j+8),inv(1^256))
        tail=inv(1^times(c,tail))
    Y1=times(times(a,tail),Y0)
    err=times(1^16,Y0)^oneplusQ^times(4^2,I)^times(128,Y1)
    check(not err&((1<<(m-3))-1))
    print("PASS: continued fraction identity modulo 2 through degree",m-4)

def check_kernel(rows,N=12):
    # Substitute integer marking variables into the formal histories and
    # evaluate (3) by coefficient arithmetic, including the Mobius argument.
    def mul(a,b):
        return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(N+1)]
    def mulpoly(v,k):
        return [k*x for x in v]
    def add(*args):
        return list(map(sum,zip(*args)))
    def neg(v):
        return mulpoly(v,-1)
    def t(v):
        return [0]+v[:-1]
    def constant(x):
        return [x]+[0]*N
    F=[row[0,0,0] for row in rows[:N+1]]
    data=[]
    for i in range(N+1):
        a=defaultdict(int)
        for (u,b,c),w in rows[i].items():a[u,b+c]+=w
        data.append(a)
    def A(x):
        return [sum(w*x**a for (a,b),w in row.items() if b==0) for row in data]
    def g(x):
        return [sum(w*x**(a+b) for (a,b),w in row.items()) for row in data]
    def V(x,y):
        return [sum(w*x**(a-1-j)*y**(b+j) for (a,b),w in row.items()
                    for j in range(a)) for row in data]
    def k(x,y):
        return add(constant(y-1),t(constant(x-y-x*y)))
    for x in (-3,-1,0,1,3,6):
        Z=[1]+[(x+1)**j for j in range(N)]
        Zpow=[constant(1)]
        for _ in range(N):Zpow.append(mul(Z,Zpow[-1]))
        def VZ(y):
            out=constant(0)
            for i,row in enumerate(data):
                for (a,b),w in row.items():
                    for j in range(a):
                        factor=w*y**(a-1-j)
                        for h in range(N-i+1):
                            out[i+h]+=factor*Zpow[b+j][h]
            return out
        def last(y):
            return mulpoly(t(mul(add(Z,constant(-1)),VZ(y))),y*y)
        check(mul(k(x,x),A(x))==add(constant(x),neg(F),last(x)))
        check(mul(k(x,x),g(x))==add(constant(x),neg(F),mulpoly(t(V(x,x)),x*x*(x-1))))
        for y in (-2,-1,0,1,2,4):
            left=mulpoly(mul(k(x,y),V(x,y)),x-y)
            right=add(mul(k(x,y),A(x)),mulpoly(t(g(y)),(x-y)*(y-1)),
                      constant(-y),F,neg(last(y)))
            check(left==right)
    print("PASS: kernel equations through degree",N,"on 36 pairs of marks")

if __name__=="__main__":
    rows=list(histories(56))
    v=[r[0,0,0] for r in rows]
    for n in range(9):
        check(v[n]==sum(avoids(p) for p in permutations(range(n))))
    print("PASS: direct enumeration through length 8")
    check_kernel(rows)
    parity(v)
    print("Initial counts:",v[:16])

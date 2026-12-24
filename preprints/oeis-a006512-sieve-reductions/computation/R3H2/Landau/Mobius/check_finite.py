"""Finite identities checked by trial factorization and exact integer cutoffs.
The real log sums in this diagnostic are floating point, not asymptotic tests.
"""
from math import isqrt, log, fsum, prod

def primes(X):
    ok = bytearray([1])*(X+1)
    ok[0]=ok[1]=0
    for p in range(2,isqrt(X)+1):
        if ok[p]:
            ok[p*p::p]=bytes((X-p*p)//p+1)
    return ok

def window(z):
    X = z**5
    H = 1
    while (H+1)**1000 <= X**249:
        H += 1
    ok = primes(X)
    pp = [r for r in range(2,isqrt(X)+1) if ok[r]]
    def factor(n):
        out = {}
        for r in pp:
            if r*r > n:
                break
            if n%r == 0:
                a=0
                while n%r==0:
                    n//=r
                    a+=1
                out[r]=a
        if n>1:
            out[n]=1
        return out
    def weights(n):
        fs = factor(n)
        div = [(1,1)]
        for r in fs:
            div += [(r*d,-sign) for d,sign in div]
        lam = log(next(iter(fs))) if len(fs)==1 else 0.
        short, long, A, U = [], [], [], []
        for d,sign in div:
            v = n//d
            b = sum(log(r) for r,a in fs.items()
                    for k in range(1,a+1) if r**k>H and v%(r**k)==0)
            (short if d<=H else long).append(sign*b)
            (A if d<=z else U).append(sign*log(v))
        s,c = fsum(short),fsum(long)
        assert abs(s+c-lam)<1e-10 and abs(fsum(A)+fsum(U)-lam)<1e-10
        if ok[n]:
            assert abs(c)<1e-10
        use = (n==prod(fs) and min(fs)**5>z and ok[n-2])
        return lam,s,c,fsum(A) if use else 0.,fsum(U) if use else 0.
    start=X//2+1
    if start%2==0:
        start+=1
    Lp,Sp,Cp,_,_ = weights(start-2)
    A=U=M=R=cor=defect=det=positive=negative=0.
    for q in range(start,X+1,2):
        L,S,C,a,u = weights(q)
        w=log(q-2) if ok[q-2] else 0.
        A+=a*w
        U+=u*w
        tw=w*log(q) if ok[q] else 0.
        det+=tw
        M+=Lp*S
        R+=Sp*C
        cor+=Cp*C
        positive+=max(Cp*C,0)
        negative+=max(-Cp*C,0)
        defect+=Lp*L-tw
        Lp,Sp,Cp=L,S,C
    base=M+R-defect
    eps = 1e-9*X
    assert abs(A+U-det)<eps and abs(det-base-cor)<eps
    assert abs(U-(base-A+cor))<eps and abs(cor-(positive-negative))<eps
    return z,H,*(round(v,6) for v in (A,U,M,R,defect,cor,det,positive,negative))
if __name__=='__main__':
    print("z H A U first mixed powerDefect double detector positive negative")
    for z in (2,3,4,5,7,9,10,12):
        print(*window(z))

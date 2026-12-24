"""Finite cross-checks for Theorem U, no auxiliary packages."""
import json, itertools, random, sys
from pathlib import Path
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from collections import defaultdict

getcontext().prec=52
tol=D("1e-39")
one=D(1)
zero=D(0)
def cv(a):return D(a.numerator)/D(a.denominator)
def phi(a,b):
    if not a:return b
    assert b>0
    return a*(a/b).ln()-a+b

def test(w,p0):
    m=len(w)
    bits=list(itertools.product([0,1],repeat=m))
    fibers=defaultdict(list)
    for b in bits:
        k=sum(b)
        y=sum(i*j for i,j in zip(w,b))
        fibers[y].append((b,p0**k*(1-p0)**(m-k)))
    p=cv(p0);q=one-p;u=p*q
    l=p.sqrt()
    z=(one-l-p)**2
    d=(one-l)*((one-l)/p).ln()+l*(l/q).ln()
    h=one+l*l.ln()**2
    H=L2=V=E=direct=E2=zero
    pairs=rows=0
    for f in fibers.values():
        mass=sum(c for b,c in f)
        P=cv(mass)
        L=-P.ln()
        H+=P*L;L2+=P*L**2
        a=[cv(sum(c for b,c in f if b[i])/mass) if any(b[i] for b,c in f) else zero for i in range(m)]
        # Compute the p-derivatives directly from every monomial.
        P1=P2=zero
        for b,c in f:
            k=sum(b)
            P1+=cv(c)*(k/p-(m-k)/q)
            P2+=cv(c)*(k*(k-1)/p**2-2*k*(m-k)/u+(m-k)*(m-k-1)/q**2)
        direct+=u*u*(P1**2/P-P2*L)
        den=sum((x-p)**2 for x in a)
        V+=P*den
        positive=zz=zero
        X=[zero]*m
        for i,j in itertools.permutations(range(m),2):
            pairs+=1
            r=cv(sum((c for b,c in f if b[i] and b[j]),F(0))/mass)
            pi=phi(r,a[i]*a[j])
            p10=cv(sum((c for b,c in f if b[i] and not b[j]),F(0))/mass)
            p00=cv(sum((c for b,c in f if not b[i] and not b[j]),F(0))/mass)
            pj=phi(p10,a[i]*(one-a[j]))
            pn=phi(p00,(one-a[i])*(one-a[j]))
            positive+=pi
            X[j]+=pj
            zz+=pn
            assert pj*(one-a[j])<=2*pi+tol
        for x,r in zip(a,X):
            b=one-x
            if b==zero or x==zero:
                assert abs(r)<tol
                continue
            rows+=1
            y=max(one,-b.ln())
            assert r*r<=r*(one+(2*positive).sqrt())+2*b*y*y*positive+tol
            assert r<=one+(2*positive).sqrt()*(one+b*y*y)+tol
        K=den+q*q*positive+p*p*zz-2*u*sum(X)
        E+=P*K
        if p<=one/64:
            k=sum(0<one-x<=l for x in a)
            E2+=P*k*k
            assert den+tol>=z*k and L+tol>=d*k
            assert K+tol>=den-2*u*k-2*p*p*q*h*h*k*k/(q-4*p/l)
    assert V+tol>=u and L2-H*H<=V/u+tol
    assert abs(E-direct)<tol
    if p<=one/64:
        upper=one/(2*d*u.sqrt())+(H/(z*d)+one/(4*d*d*u)).sqrt()
        assert E2<=V*upper*upper+tol
        assert E/V+tol>=one-2*u/z-2*p*p*q*h*h*upper*upper/(q-4*p/l)
    return [len(fibers),pairs,rows]

def main():
    assert not sys.flags.optimize
    r=random.Random(102217)
    cases=[[1],[0,-2,2],[1,2,3,4,8,16],[1]*8,[1,-1]*4,[0,0,1,0,-1,1]]
    for n in range(2,9):
        for _ in range(2):
            w=[r.randint(-5,5) for i in range(n)]
            assert any(w)
            cases.append(w)
    ps=[F(1,400),F(1,64),F(1,7),F(1,3),F(1,2),F(7,8)]
    counts=[test(w,p) for w in cases for p in ps]
    out=dict(digits=getcontext().prec,absolute_tolerance=str(tol),weights=cases,probabilities=list(map(str,ps)),
             models=len(counts),endpoint_models=2*len(cases),fibers=sum(x[0] for x in counts),
             ordered_pairs=sum(x[1] for x in counts),nondegenerate_rows=sum(x[2] for x in counts))
    f=Path(__file__).with_name('data')/'audit_surprise.json'
    if '--write' in sys.argv:f.write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
    else:assert json.loads(f.read_bytes())==out
    print('OK', {k:v for k,v in out.items() if k not in ('weights','probabilities')})
if __name__=='__main__':main()

"""Floating-point diagnostics, including direct Rényi differentiation and
an independent integral of the Legendre transform. Not used in proofs.
"""
from pathlib import Path
from math import fsum, exp, log, sqrt, cos, pi, lgamma
from functools import lru_cache
from fractions import Fraction as Q
import json,sys


@lru_cache(None)
def gauss(n):
    """Gauss-Legendre rule on [0,1]."""
    assert n%2==0
    a=[]
    for i in range(1,n//2+1):
        x=cos(pi*(i-.25)/(n+.5))
        for _ in range(15):
            p,q=1.,x
            for k in range(2,n+1):
                p,q=q,((2*k-1)*x*q-(k-1)*p)/k
            deriv=n*(p-x*q)/(1-x*x)
            if abs(q/deriv)<5e-16:break
            x-=q/deriv
        v=1/((1-x*x)*deriv*deriv)
        a.extend([((1+x)/2,v),((1-x)/2,v)])
    assert abs(fsum(v for x,v in a)-1)<1e-13
    return a


def legendre(r,p,lam,n):
    # dx = g_ll d lambda. Split at |lambda| v^r = 44 and replace
    # the exponentially small terms there by their endpoint limits.
    q=1-p
    u=p*q
    if not r:
        v=[(1.,1.)]
        h=1.
    else:
        h=min(1.,(44/abs(lam))**(1/r)) if lam else 1.
        v=[((w*h)**r,h*z) for w,z in gauss(n)]
    end=1. if lam>0 else 0.
    D=-(1-h)*log(p if end else q)
    Ip=-(1-h)*(end-p)/u
    J=(1-h)*((end-p)/u)**2
    B=C=0.
    for b,weight in v:
        t=lam*b
        cut=max(t,0.)
        a=p*exp(t-cut)
        c=q*exp(-cut)
        w=a/(a+c)
        v=a*c/(a+c)**2
        D+=weight*(w*t-cut-log(a+c))
        Ip-=weight*(w-p)/u
        J+=weight*((w-p)/u)**2
        B+=weight*b*v/u
        C+=weight*b*b*v
    return C,D,Ip,J+(B*B/C if C else 0.),J


def limits(r,p,taus,n):
    K=[]
    for z,w in gauss(n):
        for sign in (-1,1):
            power=max(1,r)
            lam=sign*(z/(1-z))**power
            jac=power*abs(lam)/(z*(1-z))
            c,I,d,y,J=legendre(r,p,lam,n)
            K.append((w*c*jac,I,d,y,J))
    assert abs(fsum(v for v,*_ in K)-1/(1+r))<1e-8
    ret=[]
    for u in taus:
        a=[(w*exp(-u*I),d,y,J) for w,I,d,y,J in K]
        v=fsum(z for z,*_ in a)
        avg=fsum(z*d for z,d,y,J in a)/v
        cur=fsum(z*(y-u*(d-avg)**2) for z,d,y,J in a)/v
        bl=fsum(z*J for z,d,y,J in a)/v
        assert cur+1e-10>=bl>0
        ret.append([v,cur,bl])
    return ret


def model(m,r,p):
    # Return rows (log P, P'/P, (log P)'').
    q=1-p
    if r==0:
        return [(lgamma(m+1)-lgamma(k+1)-lgamma(m-k+1)+k*log(p)+(m-k)*log(q),
                 k/p-(m-k)/q,-k/p**2-(m-k)/q**2) for k in range(m+1)]
    P=[(1.,0.,0.)]
    for i in range(1,m+1):
        h=i**r
        zero=[(0.,0.,0.)]*h
        P=[(q*a+p*b,q*c+p*d+b-a,q*e+p*f+2*(d-c))
            for (a,c,e),(b,d,f) in zip(P+zero,zero+P)]
    assert abs(fsum(y for y,z,u in P)-1)<1e-11
    return [(log(y),z/y,u/y-(z/y)**2) for y,z,u in P if y]


def curvature(m,r,p,t,P):
    assert t!=1
    a=[(exp(t*y),z,u) for y,z,u in P]
    v=fsum(w for w,_,_ in a)
    avg=fsum(w*z for w,z,u in a)/v
    g=-t/(1-t)*fsum(w*(u+t*(z-avg)**2) for w,z,u in a)/v
    return exp(t*(r+.5)*log(m))*v/m**(r+1),g


def diagonal(m,r,p,P):
    u=p*(1-p)
    H=-fsum(exp(y)*y for y,z,u1 in P)
    V=fsum(exp(y)*(y+H)**2 for y,z,u1 in P)
    b,c,d=(sum(i**(j*r) for i in range(1,m+1)) for j in (2,3,4))
    c=c*c/b**3
    d=d/b**2
    E=.5+(1-6*u)*d/(4*u)-(1-4*u)*c/(3*u)
    vals=[]
    for t in [.5,1.5,2.]:
        _,g=curvature(m,r,p,t,P)
        e=.5-u+(1/u-3)*((2-t)*c/(6*t)-(1-t)*d/(4*t))
        vals.append([t,u*u*g,e])
    return dict(variance=V,prediction=E,bulk=vals)


def coefficient_checks():
    for n in range(1,151):
        t=Q(n,70)
        w=15/t**3-18/t**2+9/t
        assert t*15*(1/t-1)**3/72+t*(t-1)*w/72==(1-t)*(t-2)/(12*t)
        c=Q((2*n+1)**3,(3*n+1)**2)
        d=Q((2*n+1)**2,4*n+1)
        assert 3*d<4*c and Q(3,4)<(c-1)/(d-1)<1
        v=Q(1,2*n+1)
        z=Q(1,4*n+1)
        w=Q(1,3*n+1)
        assert 5*(w/v**3)**2*v**3/24-(3*w*w/v**5-z/v**4)*v**2/8==d/8-c/6


def overshoot(r,p):
    u=p*(1-p)
    ref=(.5-u)/u**2
    c3=(2*r+1)**3/(3*r+1)**2
    c4=(2*r+1)**2/(4*r+1)
    coeff=(4*c3-3*c4)/12*(1/u-3)/u**2
    grid=[k/10 for k in range(1,151)]
    nodes=limits(r,p,grid,112)
    peak,tau=max((s*z[1],s) for s,z in zip(grid,nodes))
    assert peak>ref and 0<tau<15
    big=[128,256,512]
    slope=[s*(s*z[1]-ref) for s,z in zip(big,limits(r,p,big,256))]
    assert slope[0]>slope[1]>slope[2]>coeff>0
    assert abs((2*slope[2]-slope[1])/coeff-1)<.002
    return dict(grid_peak=peak,grid_arg=tau,limit=ref,first_order=coeff,tail=slope)


def main():
    coefficient_checks()
    dest=Path(__file__).resolve().parent/'data'/'audit_boundary.json'
    report=[]
    taus=[0.,.001,.5,2.,8.,32.]
    for r,N in [(0,[128,1024,8192]),(1,[48,96,160]),(2,[24,48])]:
        for p in [.5,.3]:
            val=limits(r,p,taus,112)
            alt=limits(r,p,taus,72)
            assert max(abs(x-y) for s,t in zip(val,alt) for x,y in zip(s,t))<1e-6
            if not r:
                assert abs(val[0][1]-(1/p**2+1/(1-p)**2)/2)<1e-7
            exps=[]
            for m in N:
                P=model(m,r,p)
                finite=[]
                for tau in taus[1:]:
                    if tau>=m:continue
                    z,g=curvature(m,r,p,tau/m,P)
                    assert g>0
                    finite.append([tau,z,g/tau])
                exps.append(dict(m=m,values=finite,**diagonal(m,r,p,P)))
            report.append(dict(degree=r,p=p,tau=taus,integrals=val,cases=exps,overshoot=overshoot(r,p)))
            print('OK',r,p,round(val[3][1],8),round(finite[2][2],8))
    if '--write' in sys.argv:
        dest.write_text(json.dumps(report,indent=2)+'\n',encoding='utf8',newline='\n')
    else:
        def check(a,b):
            if isinstance(a,float):assert abs(a-b)<1e-7*max(1,abs(a)),(a,b)
            elif isinstance(a,list):
                assert len(a)==len(b)
                for x,y in zip(a,b):check(x,y)
            elif isinstance(a,dict):
                assert set(a)==set(b)
                for k,v in a.items():check(v,b[k])
            else:assert a==b
        check(report,json.loads(dest.read_bytes()))


if __name__=='__main__':main()

"""High precision coordinates for viewing only. Exact proofs and signs are separate."""
from decimal import Decimal as D, getcontext
from math import gcd
import json
from pathlib import Path
from check66 import B, C, eval_at

getcontext().prec = 160

def sqrt(x):
    return D(x).sqrt()

def tate(n):
    if n == 21:
        t = (1+sqrt(2))*(3-sqrt(5))/2
        b,c = t**2*(t-1),t*(t-1)
        r = (6*t**3 - 45*t**2 + 30*t+4)/26
        s = -(3*t-2)*(t**2+4*t-1)/39
    else:
        assert n==33
        h = sqrt(5)
        p,q,w = 3*(h-1)/2,-4-5*h,(-13-h)/2
        R = 7+3*h
        a = (p+sqrt(p*p-4*(q-R)))/2
        e = (a*R-w)/(2*a-p)
        z = (-a-sqrt(a*a-4*e))/2
        t = (z+sqrt(z*z-4))/2
        b,c = eval_at(B,t)/207,eval_at(C,t)/207
    H = (1-c)**2-4*b
    def f(u):
        return 4*u**3+H*u**2-2*b*(1-c)*u+b**2
    def add(P,Q):
        if P is None:return Q
        if Q is None:return P
        x,y = P
        u,v = Q
        if x==u:
            if y==-v:return None
            m = (12*x*x+2*H*x-2*b*(1-c))/(2*y)
        else:
            m = (y-v)/(x-u)
        z = (m*m-H)/4-x-u
        return z,-y+m*(x-z)
    P = D(0),-b
    if n==33:
        T = P
        for _ in range(32):
            T = add(T,P)
        assert abs(T[1])<D('1e-80')
        r = T[0]
        Q = add(P,P)
    else:
        Q = add(P,(s,sqrt(f(s))))
    J = H+4*r
    K = -2*b*(1-c)+r*J
    e1,e2,e3 = sorted([r,(-J+sqrt(J*J-16*K))/8,(-J-sqrt(J*J-16*K))/8])
    assert max(abs(f(e)) for e in [e1,e2,e3]) < D('1e-80')
    d = e3-e1
    k = (e3-e2)/d
    pos = []
    T = Q
    for i in range(1,n//2+1):
        x,y = T
        assert x>e3 and abs(y*y-f(x)) < D('1e-80')
        pos.append((sqrt(d/(x-e3)), i if y>0 else n-i))
        T = add(T,Q)
    pos.sort()
    step=pos[0][1]
    assert gcd(n,step)==1
    assert [(i*step)%n for i in range(1,n//2+1)]==[j for y,j in pos]
    pos = [p for p,j in pos]
    return pos,k,step

def fifteen():
    w = 13-sqrt(61)
    r = (w+sqrt(w*w+4))/2
    b = (w+1)/r**2
    u = r*(1-b)/2
    a = u*u-1-b
    z = 4*b+w*w*(w+1)/(3*r*r)
    y = (sqrt(z)+sqrt(12*b-z+8*a*b/sqrt(z)))/2
    t = sqrt(y/b)
    d = (b*t**4-1)/2
    e = r*(b*r*r-1-u)
    s = (t*e-r*d)/(b*r*r*t*t-1)
    v = (d-t*u)/(b*t*t-1)
    h = (r*d+t*e)/(b*r*r*t*t-1)
    j = (t*u+d)/(b*t*t-1)
    # Rescale with the larger quadratic root so that the center has negative abscissa.
    k = (a+sqrt(a*a-4*b))/2
    return [sqrt(k)*i for i in [s,v,D(1),h,t,r,j]], b/k**2, 1

def sample(n):
    pos,b,m = fifteen() if n==15 else tate(n)
    s = pos[0]
    A = sqrt(1+s*s)
    B0 = sqrt(1+b*s*s)
    cx = (B0-A)/(B0+A)
    rho = 2/(A+B0)
    t = [D(0),*pos,*[-x for x in reversed(pos)]]
    def point(x):
        return ((1-x*x)/(1+x*x),2*x/(1+x*x))
    pp = [point(x) for x in t]
    lengths, contacts, errors = [],[],[]
    for i,(x,y) in enumerate(pp):
        u,v = pp[(i+1)%n]
        L = sqrt((x-u)**2+(y-v)**2)
        val = ((u-x)*(-y)-(v-y)*(cx-x))/L
        lengths.append(L)
        contacts.append([float(cx+rho*(v-y)/L),float(-rho*(u-x)/L)])
        errors.append(abs(val-rho))
    assert max(errors) < D('1e-80')
    assert 0<rho<1-abs(cx) and max(lengths)>min(lengths)
    fmt=lambda x: format(x,'.28g')
    print(n,'beta',float(b),'step',m,'center, radius',float(cx),float(rho),
          'sides',float(min(lengths)),float(max(lengths)), 'residual',float(max(errors)))
    return dict(n=n,beta=fmt(b),step=m,center=fmt(cx),radius=fmt(rho),
        slopes=[fmt(x) for x in t],vertices=[[fmt(x),fmt(y)] for x,y in pp],
        sides=[fmt(L) for L in lengths],contacts=contacts)

if __name__=="__main__":
    values = [sample(n) for n in (15,21,33)]
    Path(__file__).with_name('polygons.json').write_text(
        json.dumps(values,indent=2)+'\n',encoding='utf8')

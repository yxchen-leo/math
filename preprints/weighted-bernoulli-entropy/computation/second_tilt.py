"""Second, independent enclosure of the continuous four-fiber inequalities.

Python >= 3.10, no third-party packages. Run with -B, without -O.
Each quadratic bound is tested at both endpoints of the linear parameter.
Dyadic cells have sorted coordinates. There is NO dependence on tilt_boxes.c.
"""
from itertools import product,combinations_with_replacement
from functools import lru_cache
from math import factorial
from fractions import Fraction as Q
import json,sys
from pathlib import Path

S=10**18


class Box:
    __slots__=('l','h')
    def __init__(self,x):
        self.l=self.h=x*S
    @staticmethod
    def pair(a,b):
        v=Box.__new__(Box)
        v.l,v.h=a,b
        return v
    def __add__(self,u):
        if type(u)==int:return Box.pair(self.l+u*S,self.h+u*S)
        return Box.pair(self.l+u.l,self.h+u.h)
    __radd__=__add__
    def __neg__(self):return Box.pair(-self.h,-self.l)
    def __sub__(self,u):return self+(-u)
    def __rsub__(self,u):return (-self)+u
    def __mul__(self,u):
        if type(u)==int:
            if u>=0:return Box.pair(u*self.l,u*self.h)
            return Box.pair(u*self.h,u*self.l)
        a,b,c,d=self.l*u.l,self.l*u.h,self.h*u.l,self.h*u.h
        return Box.pair(min(a,b,c,d)//S,-(-max(a,b,c,d)//S))
    __rmul__=__mul__
    def __truediv__(self,d):
        if type(d)==int:
            assert d>0
            return Box.pair(self.l//d,-(-self.h//d))
        assert d.l>0
        return self*Box.pair(S*S//d.h,-(-S*S//d.l))
    def sq(self):
        m=0 if self.l<=0<=self.h else min(self.l**2,self.h**2)
        return Box.pair(m//S,-(-max(self.l**2,self.h**2)//S))
    def exp(self):return Box.pair(exp_pt(self.l).l,exp_pt(self.h).h)
    def log(self):return Box.pair(log_pt(self.l).l,log_pt(self.h).h)


@lru_cache(maxsize=40000)
def exp_pt(x):
    assert -6*S<=x<=6*S
    u=Box.pair(x,x)/32
    y=Box(1)
    for j in range(15,0,-1):
        y=1+y*u/j
    y+=Box.pair(-1,1)
    for j in range(5):
        y=y.sq()
    return y


def log_at(x):
    # 1 <= x <= 2
    assert S<=x.l<=x.h<=2*S
    y=(x-1)/(x+1)
    z=y.sq()
    w=Box(0)
    for i in range(39,0,-2):
        w=Box(1)/i+z*w
    return 2*y*w+Box.pair(0,1)


L=log_at(Box(2))


@lru_cache(maxsize=40000)
def log_pt(x):
    assert x>0
    k=x.bit_length()-S.bit_length()
    if (x<<max(0,-k))<(S<<max(0,k)):k-=1
    y=Box.pair(x,x)
    y=y/(1<<k) if k>=0 else y*(1<<(-k))
    return log_at(y)+k*L


def load():
    table=Path(__file__).with_name("data")/"tilt_rows.txt"
    for line in table.read_text(encoding='ascii').splitlines():
        yield tuple(Box(int(v))/10**9 for v in line.split())


def verify(row,r):
    t,A,extent,*p=row
    B=Box.pair((21*t/25).l,t.h)
    E,H,J=p[19:]
    U,V,C=p[3*r+4:3*r+7]
    slope=H/4+V+(U-V)/r
    assert extent.l==extent.h and extent.h<=6*S

    @lru_cache(maxsize=40000)
    def endpoint(y):
        z=[Box.pair(w,w) for w in y]
        mean=sum(z)/r
        z2=sum(x.sq() for x in z)/r
        z4=sum(x.sq().sq() for x in z)/r
        right=t*(E+C)+H*z2/4+J*z4/(16*t)+U*mean.sq()+V*(z2-mean.sq())
        X=Box(0)
        Y=Box(0)
        for pol in (1,-1):
            x=[v*pol for v in z]
            w=[v.exp() for v in x]
            W=sum(w)
            h=W.log()
            m=sum(b*v for b,v in zip(w,x))/W
            for b,v in zip(w,x):
                ell=h-v
                X+=b*(ell*(A-v.sq())+(v-m).sq())
                Y+=b*ell*v
        return (r*right-X/2-B*Y).l

    def diag(box):
        ds=[2*slope+12*x.sq()*J/(16*t) for x in box]
        # The unsymmetrized loss is log(W)*R + sum w*(z^2-z*u) - M^2/W.
        for s in (1,-1):
            z=[s*x for x in box]
            w=[x.exp() for x in z]
            W=sum(w)
            L=W.log()
            M=sum(a*x for a,x in zip(w,z))
            Vals=[A+2*B*x-x.sq() for x in z]
            R=sum(a*u for a,u in zip(w,Vals))
            for i,(x,a,u) in enumerate(zip(z,w,Vals)):
                p=a/W
                du=2*(B-x)
                v=x.sq()-x*u
                dv=2*x-u-x*du
                ddv=2-2*du+2*x
                dm=a*(x+1)
                ddm=a*(x+2)
                part=p*(1-p)*R+2*p*a*(u+du)+L*a*(u+2*du-2)+a*(v+2*dv+ddv)
                ratio=(2*dm.sq()+2*M*ddm-4*p*M*dm+(2*p.sq()-p)*M.sq())/W
                ds[i]-=(part-ratio)/2
        return sum(max(x.h,0) for x in ds)

    # Start with 8 slabs in each direction. The reflection x -> -x
    # and the coordinate-permutation action leave the inequality invariant.
    # Choose exactly one of every pair of reflected sorted cells.
    signs=list(product((0,1),repeat=r))
    count=leaves=depth=0
    todo=[(3,k) for k in combinations_with_replacement(range(8),r)
          if k[0]+k[-1]<8]
    while todo:
        h,k=todo.pop()
        count+=1
        depth=max(depth,h)
        assert h<22
        n=1<<h
        cuts=[((2*j-n)*extent.l//n,-(-((2*j+2-n)*extent.l)//n)) for j in k]
        box=[Box.pair(l,u) for l,u in cuts]
        width=max(u-l for l,u in cuts)
        corr=diag(box)*width**2
        if all(8*S*S*endpoint(tuple(interval[m] for interval,m in zip(cuts,mask)))>=corr
               for mask in signs):
            leaves+=1
            continue
        for mask in signs:
            v=tuple(2*j+d for j,d in zip(k,mask))
            if v[0]+v[-1]<2*n and tuple(sorted(v))==v:todo.append((h+1,v))
    ans=dict(r=r,visited=count,leaves=leaves,depth=depth,vertex_evaluations=endpoint.cache_info().misses)
    endpoint.cache_clear()
    return ans


def run(first=0,last=17,low=2,high=4):
    assert 0<=first<=last<=17 and 2<=low<=high<=4
    assert 2*S*Q(3,16)**16/factorial(16)<1
    assert Q(2*S,41*3**41)*Q(9,8)<1
    for i,row in enumerate(load()):
        if not first<=i<=last:continue
        for r in range(low,high+1):
            yield dict(node=i,**verify(row,r))


if __name__=="__main__":
    if not __debug__:raise RuntimeError('Do not disable assertions.')
    for v in run(*map(int,sys.argv[1:])):
        print(json.dumps(v,separators=(',',':')),flush=True)

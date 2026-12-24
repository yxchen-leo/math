"""A necessary inverse test at K+E. K=1 at two, 0 at odd primes."""
from math import gcd
from functools import lru_cache

def two(a):return a&-a
@lru_cache(None)
def divs(n):
    return [d for d in range(2,n+1) if n%d==0]
@lru_cache(None)
def base(L,b):
    W=two(L);O=L//W
    return O*(b*pow(O,-1,W)%W)
def horizon(E,b):
    odd=abs(E)//two(E)
    return odd*two(E+b)
def upto(i,b,top):
    if i and i+b:
        m=(abs(i)//two(i))*two(i+b)
        for d in divs(m):
            if d>top:break
            yield d
    else:
        for d in range(2,top+1):
            if not i and b%d%two(d)==0:yield d
            elif not i+b and i%(d//two(d))==0:yield d

def back(R,E,b=1,W=12,L=38,show=False,unit=0,top=None,trace=None):
    D=unit or horizon(E,b)
    s={(u,0) for u in range(1,6*D+1) if (R-6)*u<6*D and
       (R<7 or 2**(R-7)*u<6*D) and (top is None or u<=top)}
    cost=0;flat=[];maxn=len(s)
    def ok(x,z,i,j,g):
        # x,z are from the output on a division, and from the input on an addition
        if j*x==D*z:return False
        m=base(D*g*W,b)+E
        assert m%D==0
        if (m-j)%g:return False
        return gcd((m//D*x-z),gcd(W,(m-j)//g))==1
    for j in range(1,L+1):
       if not s:return (j-1,cost,flat,[],maxn)
       i=E-j;cost+=len(s);t=set()
       for u,z in s:
          v=u-D;a=z+R-j
          if v>=0 and a*D<(j-R+6)*v+6*D and ok(v,a,i,j,1):
              if v:t.add((v,a))
              elif a<0:flat.append((j,-a,u,z))
          for g in upto(i,b,6*D//u):
              v=g*u;a=g*z
              if a*D>=(j-R+6)*v+6*D:continue
              if ok(u,z,i,j,g):t.add((v,a))
       if trace is not None:trace.append(t)
       if show:print(j,len(t),sorted(t)[:10],flat[:3],flush=True)
       s=t
       maxn=max(maxn,len(t))
    return (L+1,cost,flat,sorted(s),maxn)
if __name__=='__main__':
    from sys import argv
    for R in map(int,argv[1:]):
        for W in [12,120,2520]:
            left=[];m=0;n=0
            for E in range(1,50):
                p,c,f,s,peak=back(R,E,W=W,L=50)
                n+=c;m=max(m,p)
                if f or s:left.append((E,p,len(f),len(s)))
            print(R,W,n,m,len(left),left[:14],flush=True)

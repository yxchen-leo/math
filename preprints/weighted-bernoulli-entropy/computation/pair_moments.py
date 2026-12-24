"""Exact multivariate Bernstein checks for common-position moments.

The variables of the formal polynomials are y=d/m, v=sqrt(m*B), e=1/m.
After the odd powers of v cancel we use T=v^2 as the second variable.
"""
from math import comb, lcm
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache

# These are 10000 times the coefficients in increasing EVEN degree.
P=(780,1800,-2700,760,-92,4)


class Poly(dict):
    def __init__(self,v=0):
        if isinstance(v,dict): super().__init__({k:c for k,c in v.items() if c})
        elif not v:super().__init__()
        else:super().__init__({(0,0,0):v})

    def __add__(self,other):
        z=self.copy()
        for k,c in Poly(other).items():z[k]=z.get(k,0)+c
        return Poly(z)

    __radd__=__add__

    def __neg__(self):return self*(-1)

    def __sub__(self,x):return self+(-x)
    def __rsub__(self,x):return (-self)+x

    def __mul__(self,other):
        z={}
        other=Poly(other)
        for (a,b,c),u in self.items():
            for (d,e,f),v in other.items():
                i=(a+d,b+e,c+f)
                z[i]=z.get(i,0)+u*v
        return Poly(z)

    __rmul__=__mul__

    def __pow__(self,n):
        assert n>=0
        val=Poly(1)
        for _ in range(n):val=val*self
        return val

    def at(self,y,v,e):
        return sum(t*y**i*v**j*e**k for (i,j,k),t in self.items())


y=Poly({(1,0,0):1})
v=Poly({(0,1,0):1})
e=Poly({(0,0,1):1})


@lru_cache(None)
def moments(order=10):
    # E w^j, w=(X-p)/sqrt(mu), X one Bernoulli variable
    raw=[Poly(1),Poly()]
    for n in range(2,order+1):
        raw.append(e*(raw[-2]+2*v*raw[-1]))
    divided=[Poly() for _ in raw]
    for n in range(2,order+1):
        assert all(k>=1 for i,j,k in raw[n])
        divided[n]=Poly({(i,j,k-1):t for (i,j,k),t in raw[n].items()})

    @lru_cache(None)
    def partitions(n,k):
        # Sum over partitions of n labelled positions into k blocks of size >=2.
        if k==0:return Poly(int(n==0))
        if 2*k>n:return Poly()
        return sum((comb(n-1,j-1)*divided[j]*partitions(n-j,k-1)
                    for j in range(2,n+1)),Poly())

    fact=[Poly(1)]
    for k in range(order//2):
        fact.append(fact[-1]*(1-y-k*e))
    centered=[sum((fact[k]*partitions(n,k) for k in range(n//2+1)),Poly())
              for n in range(order+1)]
    shift=v*(y-e)
    ans=[]
    for n in range(0,order+1,2):
        z=sum((comb(n,i)*shift**(n-i)*centered[i] for i in range(n+1)),Poly())
        assert all(j%2==0 for i,j,k in z)
        ans.append(Poly({(i,j//2,k):c for (i,j,k),c in z.items()}))
    return ans


def paired(coeff=P):
    return sum((c*f for c,f in zip(coeff,moments(2*(len(coeff)-1)))),Poly())


def tensor(f,side):
    """Control tensor on the box [0,side], multiplied by a positive integer."""
    dims=tuple(max(k[j] for k in f) for j in range(3))
    scale=1
    for j,D in enumerate(dims):
        scale*=lcm(*(comb(D,k) for k in range(D+1)))*Q(side[j]).denominator**D
    scale*=lcm(*(Q(c).denominator for c in f.values()))
    tab={}
    for k,c in f.items():
        t=Q(scale)*c
        for i,j,D in zip(k,side,dims):
            t=t*Q(j)**i/comb(D,i)
        assert t.denominator==1
        tab[k]=t.numerator
    for j,D in enumerate(dims):
        B={}
        for key,x in tab.items():
            for i in range(key[j],D+1):
                z=key[:j]+(i,)+key[j+1:]
                B[z]=B.get(z,0)+x*comb(i,key[j])
        tab=B
    values=tuple(tab.get(k,0) for k in product(*(range(d+1) for d in dims)))
    return dims,values,scale


def halves(dims,values,j):
    D=dims[j]
    s=1
    for i in dims[j+1:]:s*=i+1
    t=s*(D+1)
    left=[0]*len(values)
    right=[0]*len(values)
    for a in range(0,len(values),t):
        for b in range(a,a+s):
            row=values[b:b+t:s]
            for k in range(D+1):
                left[b+k*s]=row[0]<<(D-k)
                right[b+(D-k)*s]=row[-1]<<(D-k)
                row=[p+q for p,q in zip(row,row[1:])]
    return tuple(left),tuple(right)


def nonnegative(f,side,limit=22):
    dims,data,scale=tensor(f,side)
    stack=[(data,0)]
    depth=count=0
    while stack:
        values,k=stack.pop()
        if min(values)>=0:
            count+=1
            depth=max(depth,k)
            continue
        if k>=limit:
            return False,k,count
        j=(0,1,0,2)[k%4]
        stack.extend((v,k+1) for v in halves(dims,values,j))
    return True,depth,count


def direct():
    # Compare to the binomial average for integer m and rational p.
    tests=0
    f=paired()
    for m in range(2,21):
        for d in range(2,m+1,2):
            for p in [Q(1,2),Q(3,7),Q(2,9)]:
                q=1-p
                n=m-d
                T=m*(1-2*p)**2/(4*p*q)
                val=0
                for i in range(n+1):
                    x=(i+Q(d,2)-m*p-Q(1,2)+p)**2/(m*p*q)
                    val+=comb(n,i)*p**i*q**(n-i)*sum(c*x**j for j,c in enumerate(P))
                assert f.at(Q(d,m),T,Q(1,m))==val
                tests+=1
    return tests

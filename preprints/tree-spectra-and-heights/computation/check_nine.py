"""Nine-leaf example: identify the maximizing face, then certify the price.

Decimal arithmetic is used only to find a trial probability distribution.
Every proof inequality is checked with exact integers and fractions.
"""
from decimal import Decimal as D,localcontext
from fractions import Fraction as F
from functools import lru_cache
from math import ceil
import json
import flag_scores as fs
import rectangular_dp as rd
import four_price as fp
import tree_loss as tl

words=["101100101110111","111101010110101","101010011000111","011111001110000","001011011011111","110010110110111","110101010110111","011110110110000","101011010110111"]
initial=[1830317348,1104316814,31856593,672825332,1820295315,230528344,2350030380,803416579,1156413295]
normals=[[0,3,4,5,6,7,8],[7,8,9],[0,3,4,7,8,10],[0,3,4,11],[3,4,12],[1,2,13],[3,4,14]]
caps=[4,2,4,2,2,2,2]
private=[5,9,10,11,12,13,14]
W=[6,1,2,7,4,3,1,5,2,2,3,1,1,2,1]
V=[[int(a) for a in row] for row in words]
dif=[[p-q for p,q in zip(v,V[0])] for v in V[1:]]


def solve(mat,vec):
    n=len(mat)
    A=[list(row)+[x] for row,x in zip(mat,vec)]
    for i in range(n):
        p=max(range(i,n),key=lambda j:abs(A[j][i]))
        A[i],A[p]=A[p],A[i]
        assert A[i][i]
        A[i]=[q/A[i][i] for q in A[i]]
        for j in range(n):
            if j!=i:
                A[j]=[a-A[j][i]*b for a,b in zip(A[j],A[i])]
    return [a[-1] for a in A]


def coordinates(t):
    return [sum(t[j]*V[j][i] for j in range(9)) for i in range(15)]


def trial():
    with localcontext() as dc:
        dc.prec=95
        t=[D(a)/sum(initial) for a in initial]
        for _ in range(5):
            x=coordinates(t)
            c=[w*((2-z)/z).ln()/2 for w,z in zip(W,x)]
            neg=[w/(z*(2-z)) for w,z in zip(W,x)]
            hess=[[sum(a*b*g for a,b,g in zip(row,col,neg)) for col in dif] for row in dif]
            step=solve(hess,[sum(a*b for a,b in zip(row,c)) for row in dif])
            t[1:]=[a+b for a,b in zip(t[1:],step)]
            t[0]=1-sum(t[1:])
        den=10**56
        nums=[int(a*den) for a in t]
        nums[0]+=den-sum(nums)
        return nums


# Enclose ln via the positive series for 2*atanh. Round each term
# down, and add the explicit geometric remainder and rounding budget.
scale=10**94


def unitlog(x):
    x=F(x)
    assert 1<=x<=2
    a,b=x.numerator-x.denominator,x.numerator+x.denominator
    s,t=a,b
    value=0
    m=104
    for k in range(m):
        value+=(2*s*scale)//((2*k+1)*t)
        s*=a*a
        t*=b*b
    rest=(2*s*b*b*scale)//((2*m+1)*t*(b*b-a*a))+1
    return F(value,scale),F(value+m+rest,scale)


ln2=unitlog(2)


@lru_cache(None)
def log2(z):
    assert z>=1
    e=z.numerator.bit_length()-z.denominator.bit_length()
    if z<2**e:
        e-=1
    yl,yu=unitlog(z/2**e)
    return e+yl/ln2[1],e+yu/ln2[0]


def verify(nums):
    assert len(nums)==9 and all(type(i)==int and i>0 for i in nums)
    t=[F(u,sum(nums)) for u in nums]
    assert min(t)>F(3,1000)
    x=coordinates(t)
    assert min(x)>F(1,100) and max(x)<F(998,1000)
    lo=hi=0
    c=[]
    for w,z in zip(W,x):
        a,b=log2((2-z)/z)
        v,u=log2(2/(2-z))
        lo+=w*(v+z*a/2)
        hi+=w*(u+z*b/2)
        c.append((w*a/2,w*b/2))
    eps=F(0)
    for i,(a,b) in enumerate(c):
        p=[j for N,j in zip(normals,private) if i in N]
        eps+=max(abs(a-sum(c[j][1] for j in p)),abs(b-sum(c[j][0] for j in p)))
    # The optimum on the simplex is within 2 eps of x.  The first 8
    # differences have inverse with entries <= 2. Hence every weight
    # displacement is <= 8*8*2*2*eps. All nine stay strictly positive.
    assert 256*eps<min(t)
    assert 2*eps<1-max(x)
    upper=hi+eps**2/2
    return lo,upper,eps


def geometry():
    with open("examples/nine_mixed.json",encoding="utf-8") as stream:
        g,w,pairs=fs.data(json.load(stream))
    es=fp.edges(g)
    assert [g[i][j] for i,j in es]==W
    for row in V:
        assert [sum(row[i] for i in N) for N in normals]==caps
    for col,i in enumerate(private):
        assert [k for k,ns in enumerate(normals) if i in ns]==[col]
    mat=[[F(v) for v in row[:8]] for row in dif]
    inverse=[solve(mat,[F(int(i==j)) for i in range(8)]) for j in range(8)]
    assert max(abs(x) for row in inverse for x in row)<2
    print("PASS affine dimension 8 and 7 independent tight upper bounds; inverse entries < 2")
    for ns,goal in list(zip(normals,caps))+[(set(i for i,x in enumerate(row) if x),sum(row)) for row in V]:
        graph=fp.as_graph(g,{e:int(i in ns) for i,e in enumerate(es)})
        assert fs.solve(graph,w,pairs).score==rd.direct(graph,w,pairs)[0]==goal
    print("PASS 9 feasible rectangular sets and 7 valid supporting inequalities by both algorithms")


def check():
    geometry()
    lo,hi,eps=verify(initial)
    assert eps<F(1,10**8)
    print("PASS short integer mixture, sum of absolute gradient errors <",str(ceil(eps*10**12))+"e-12")
    print("short enclosure",tl.digits(lo,hi,15))
    nums=trial()
    lo,hi,eps=verify(nums)
    assert sum(nums)==10**56 and eps<F(1,10**53)
    assert hi-lo<F(1,10**85)
    left,right=tl.digits(lo,hi,80)
    assert int(right.replace(".",""))-int(left.replace(".",""))==1
    print("PASS large integer mixture, denominator 10^56, residual < 10^-53")
    print("numerators",nums)
    print("PASS rational value bound, two consecutive decimal endpoints at 80 places")
    print("lower",left)
    print("upper",right)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions are required")
    check()

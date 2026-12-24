"""Rational part of the uniform four-representation proof.

Tests all column matrices, multivariate parameters, interpolation and tail.
The four-variable analytic check is separate (tilt_boxes.c).
"""
from fractions import Fraction as Q
from pathlib import Path
from math import factorial,comb
import json

D=10**9
FILE=Path(__file__).with_name("data")/"tilt_rows.txt"


def rows():
    raw=FILE.read_text(encoding="ascii").splitlines()
    table=[tuple(Q(int(x),D) for x in line.split()) for line in raw]
    assert all(len(v)==25 and all(abs(x)<5 for x in v[3:]) for v in table)
    assert len(table)==18
    assert 0<table[0][0]<=Q(1,6400)
    assert table[-1][0]==Q(73,100)
    return table


def elementary():
    # Taylor remainders used by the C interval evaluator.
    assert 2**39*Q(3,8)**13/factorial(13)/(1-Q(3,8*14))<1
    assert 2**39*Q(2,27*3**27)*Q(9,8)<1
    # Imbalance of at least .16 in expectation for m>=8.
    for m in range(8,64):
        left=1<<m
        s=0
        for k in range(m):
            left-=4*comb(m,k)*4**k
            s+=max(0,left)
        assert 25*s>=4*m*2**m
    assert 5**25*(Q(3,5)**25*20**4)**64<1
    # u, eta, tail exponent, and the exceptional contribution.
    t=Q(73,100)
    assert Q(86,100)**2>t
    b=1-t/24
    assert Q(7,8)*b>Q(84,100) and Q(7,8)*b*b>Q(81,100)
    assert (1+Q(86,100)*14)*Q(14,10)+1<49
    assert Q(2,7)+Q(86,100)<Q(115,100)
    assert Q(14,10)>0 and sum(Q(14,10)**k/factorial(k) for k in range(9))>4
    assert (32*49*Q(700,585) <
            sum(Q(1848,100)**k/factorial(k) for k in range(51))/40000)


def psd(h):
    # Positive definiteness by completing successive squares.
    assert all(h[i][j]==h[j][i] for i in range(len(h)) for j in range(len(h)))
    while h:
        a=h[0][0]
        assert a>0
        h=[[h[i][j]-h[i][0]*h[0][j]/a for j in range(1,len(h))]
           for i in range(1,len(h))]


def columns(row):
    t,A,L,*x=row
    assert 0<L<=6 and L*16==int(L*16) and 0<=A<=1 and x[0]==0 and x[6]>=0
    assert x[7]==x[8]==0 and min(x[19:])>=0 and x[19]+x[9]>=0
    f=[Q(0),*x[:4]]
    def g(i,j):
        if not i or not j or i==j:return 0
        if i<j:return -g(j,i)
        assert j==1 and i in (2,3)
        return x[2+i]
    for r in range(1,5):
        u,v,w=x[4+3*r:7+3*r]
        assert u>=-2 and v>=-2 and w>=-1
        for k in range(r+1):
            assert -(f[r-k]+f[k])/r>=w+x[6]*(2*k!=r)
        if r==1:continue
        types=range(2**(r-1))
        matrix=[]
        for i in types:
            line=[]
            for j in types:
                a=(i&j).bit_count()
                b=i.bit_count()-a
                c=j.bit_count()-a
                d=r-a-b-c
                h=f[a]-f[b]-f[c]+f[d]+g(a,b)-g(c,d)+g(a,c)-g(b,d)
                prod=Q((a+b-c-d)*(a+c-b-d),r*r)
                dot=Q(a+d-b-c,r)
                line.append(h/r-u*prod-v*(dot-prod))
            matrix.append(line)
        psd(matrix)


def between(l,r):
    L,A0,B0,*x=l
    R,A1,B1,*y=r
    assert 0<L<R and 49*R<=min(B0,B1)**2
    gap=Q(81,400)*(R-L)**2
    assert L-Q(81,100)*L*L+gap<=A0
    assert R-Q(81,100)*R*R+gap<=A1
    def residual(r0,s):
        t=L*(1-s)+R*s
        z=t*(1+Q(3,8)*t-Q(1,40000)-Q(1,10000))
        for c,v,a in ((L,x,1-s),(R,y,s)):
            w=v[6+3*r0]
            z-=a*(c*(v[19]+w)+t*(v[20]/4-w-Q(4,25)*v[6])+3*t*t*v[21]/(16*c))
        return z
    count=0
    def positive(a,b,c,d):
        nonlocal count
        if min(a,b,c,d)>0:
            count+=1
            return
        assert a>0 and d>0
        ab=(a+b)/2;bc=(b+c)/2;cd=(c+d)/2
        left=(ab+bc)/2;right=(bc+cd)/2
        mid=(left+right)/2
        positive(a,ab,left,mid)
        positive(mid,right,cd,d)
    for n in range(1,5):
        a,y1,y2,d=(residual(n,Q(i,3)) for i in range(4))
        # 27*y1 = 8a + 12b + 6c + d, and its reflection.
        u=27*y1-8*a-d
        v=27*y2-a-8*d
        positive(a,(2*u-v)/18,(2*v-u)/18,d)
    return count


def run():
    elementary()
    tab=rows()
    for row in tab:columns(row)
    out=[between(x,y) for x,y in zip(tab,tab[1:])]
    return dict(nodes=len(tab),positive_definite_matrices=3*len(tab),
                cubic_checks=4*len(out),leaves=sum(out))


if __name__=="__main__":
    if not __debug__:raise RuntimeError("Do not disable assertions.")
    print(json.dumps(run(),indent=2))

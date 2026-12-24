"""Verify a weight-eight, level-three double-shuffle certificate.

Python 3.10+, standard library only. Run without -O. No numerical approximations.
See 七阶积分与双重ζ值.md for the analytic conventions. Every nonempty
word is in chronological order. The real part is imposed only on the
complete target. Imaginary parts are (z-conjugate(z))/2, not divided by i.
"""
from collections import defaultdict
from functools import cache
from fractions import Fraction as Q
from itertools import product
from math import gcd, lcm
from pathlib import Path
from time import monotonic
import gzip
import json
import sys

if not __debug__:
    raise RuntimeError("The checker requires Python assertions.")

def add(a,b,c=1):
    for j,v in b.items():
        x=a.get(j,0)+c*v
        if x:a[j]=x
        else:a.pop(j,None)

@cache
def ly(w):
    return all(w<w[i:] for i in range(1,len(w)))

@cache
def br(w):
    """Standard Lyndon bracketing, expanded in the tensor algebra."""
    if len(w)==1:return {w:1}
    i=next(i for i in range(1,len(w)) if ly(w[i:]))
    assert ly(w[:i])
    out=defaultdict(int)
    for x,a in br(w[:i]).items():
        for y,b in br(w[i:]).items():
            out[x+y]+=a*b
            out[y+x]-=a*b
    return {i:c for i,c in out.items() if c}

def coordinates(n):
    L=sorted((w for w in product(range(4),repeat=n) if ly(w)),
             key=lambda w:(w.count(0),w))
    V=defaultdict(dict)
    for j,l in enumerate(L):
        for w,v in br(l).items():V[w][j]=v
    def image(row):
        d={}
        for w,c in row.items():add(d,V[w],c)
        return d
    return L,V,image

def dynkin_test(row,n):
    """Second test. Apply the functional to all left-normed brackets,
    without choosing any Lyndon basis. Work backwards through [u,a]."""
    for k in range(n,1,-1):
        other=defaultdict(int)
        for w,c in row.items():
            other[w]+=c
            other[w[1:k]+w[:1]+w[k:]]-=c
        row={w:c for w,c in other.items() if c}
    assert not row, "nonzero on a left-normed commutator"

def bar(w):
    return tuple((0,1,3,2)[i] for i in w)

def conv(w):
    return w and w[0]!=0 and w[-1]!=1

def decode(w):
    """Pole digit = 1 + cumulative phase (mod 3)."""
    a=[];p=0;k=1
    for j in reversed(w):
        if j==0:k+=1;continue
        a.append((k,(j-1-p)%3))
        p=j-1;k=1
    assert k==1
    return tuple(a)

def encode(a):
    y=0;t=()
    for k,d in a:
        y=(y+d)%3
        t=(y+1,)+(0,)*(k-1)+t
    return t

def stuff(a,b):
    if not a:
        yield b
    elif not b:
        yield a
    else:
        h=(a[0][0]+b[0][0],(a[0][1]+b[0][1])%3)
        for c in stuff(a[1:],b):yield a[:1]+c
        for c in stuff(a,b[1:]):yield b[:1]+c
        for c in stuff(a[1:],b[1:]):yield (h,)+c

def relation(label,n,s):
    """Return the linear part. The RHS is P(u)P(v) only for 'st'."""
    for w in label[1:]:
        assert w and all(type(i)==int and 0<=i<4 for i in w)
    assert sum(map(len,label[1:]))==n
    if label[0]=='conj':
        _,w=label
        d={w:1}
        add(d,{bar(w):-s})
        return d
    if label[0]=='dist':
        _,w=label
        assert conv(w) and all(i<=1 for i in w)
        d={v:3**w.count(0) for v in product(*[((0,),(1,2,3))[i] for i in w])}
        add(d,{w:-1})
        return d
    assert label[0]=='st'
    _,u,v=label
    assert (conv(u) or u==(1,)) and conv(v)
    a,b=decode(u),decode(v)
    r=defaultdict(int)
    for c in stuff(a,b):
        r[encode(c)]+=(-1)**(len(a)+len(b)+len(c))
    return {w:z for w,z in r.items() if z}

def parity(m):
    return (-1)**sum(i<0 for i in m)

def mul(a,b):
    q=defaultdict(int)
    for i,x in a.items():
        for j,y in b.items():
            q[tuple(sorted(i+j))]+=x*y
    return {i:x for i,x in q.items() if x}

def labels(n,L):
    for w in L:yield ('conj',w)
    for w in product(range(2),repeat=n):
        if conv(w):yield ('dist',w)
    for i in range(1,n//2+1):
        for u in product(range(4),repeat=i):
            if not conv(u) and u!=(1,):continue
            for v in product(range(4),repeat=n-i):
                if conv(v):yield ('st',u,v)

class Small:
    """Reduce all words of length <=4 by rational elimination.

    P is the regularized integral series. H_n is the homogeneous part of
    P^{-1} (t dP/dt) divided by n, a primitive Lie series. B=P-H.
    """
    def __init__(self):
        # a=i*pi/6 (index -1), b=log(sqrt(3)) (index 1)
        self.P={(0,):{},(1,):{},(2,):{(1,):1,(-1,):-1},(3,):{(1,):1,(-1,):1}}
        self.H=self.P.copy()
        self.weights={1:1,-1:1}
        self.next=2
        for n in range(2,5):self.solve(n)
        self.d=lcm(*(Q(v).denominator for p in [self.P,self.H] for z in p.values() for v in z.values()))
        for p in [self.P,self.H]:
            for w,z in p.items():
                assert all(sum(self.weights[t] for t in m)==len(w) for m in z)
                p[w]={m:int(v*self.d) for m,v in z.items()}

    def solve(self,n):
        L,V,image=coordinates(n)
        B={}
        for w in product(range(4),repeat=n):
            d={}
            for i in range(1,n):
                add(d,mul(self.P[w[:i]],self.H[w[i:]]),Q(n-i,n))
            B[w]=d
        X=[{} for _ in L]
        for s in [1,-1]:
            echelon={}
            for lab in labels(n,L):
                R=relation(lab,n,s)
                A=image(R)
                b={}
                if lab[0]=='st':b=mul(self.P[lab[1]],self.P[lab[2]])
                if lab[0]!='conj':
                    for w,c in R.items():add(b,B[w],-c)
                b={m:c for m,c in b.items() if parity(m)==s}
                while A:
                    j=min(A)
                    if j not in echelon:break
                    a=A[j]
                    e,f=echelon[j]
                    add(A,e,-a)
                    add(b,f,-a)
                if not A:
                    assert not b, (lab,b)
                    continue
                j=min(A)
                a=Q(1,A[j])
                echelon[j]=({t:a*c for t,c in A.items()},{t:a*c for t,c in b.items()})
            vals={}
            for j in reversed(range(len(L))):
                if j in echelon:
                    A,b=echelon[j]
                    for k,t in A.items():
                        if k!=j:add(b,vals[k],-t)
                    vals[j]=b
                else:
                    idx=s*self.next
                    self.next+=1
                    self.weights[idx]=n
                    vals[j]={(idx,):1}
                add(X[j],vals[j])
        for w in B:
            h={}
            for j,c in V[w].items():add(h,X[j],c)
            self.H[w]=h
            self.P[w]=B[w].copy()
            add(self.P[w],h)
        for w in B:
            assert self.P[bar(w)]=={m:parity(m)*v for m,v in self.P[w].items()}

def initial():
    # R=Re Li_{7,1}(exp(i*pi/3)).  The change of variable gives
    # the word (3-2)^2(0-2)^6.  D=zeta(5,3) has word 10010000.
    d={w:270*(-1)**w.count(2)
       for w in product((3,2),(3,2),*[(0,2)]*6)}
    add(d,{(1,0,0,1,0,0,0,0):7})
    return d

def normalize(p,h):
    a=lcm(*(Q(c).denominator for t in [p,h] for c in t.values()))
    b=gcd(*(int(a*c) for t in [p,h] for c in t.values())) or 1
    return [{w:int(a*c)//b for w,c in t.items() if c} for t in [p,h]]+[Q(b,a)]

class Reduce:
    """Handle the real part of m*P(w) or m*H(w), |w|>4, plus small monomials."""
    def __init__(self):
        self.small=Small()
        self.state={n:defaultdict(lambda:[{},{}]) for n in range(5,9)}
        self.state[8][()][0].update(initial())
        # Add 125*zeta(3)*zeta(5) - (799331/5184)*zeta(8).
        self.pure={(-1,)*8:-Q(799331*6**8,5184*9450)}
        for m,c in self.small.P[(1,0,0)].items():
            self.state[5][m][0][(1,0,0,0,0)]=Q(125*c,self.small.d)
        self.count=0

    def run(self,supply):
        start=monotonic()
        for n in [8,7,6,5]:
            L,V,image=coordinates(n)
            cases=0
            for m,(p,h) in sorted(self.state[n].items()):
                if not p and not h:continue
                assert sum(self.small.weights[j] for j in m)+n==8
                p,h,scale=normalize(p,h)
                t=image(p)
                add(t,image(h))
                if t:
                    den,rows=supply(n,m,t)
                else:den,rows=1,[]
                assert type(den)==int and den>0
                # Verify the supplied rational row combination exactly,
                # with all denominators cleared. No assumption on matrix rank.
                forms={w:x*den for w,x in p.items()}
                test={j:x*den for j,x in t.items()}
                defect=forms.copy()
                add(defect,h,den)
                rhs=[]
                for label,num in rows:
                    assert type(num)==int
                    r=relation(label,n,parity(m))
                    add(test,image(r),-num)
                    add(defect,r,-num)
                    if label[0]!='conj':add(forms,r,-num)
                    if label[0]=='st':rhs.append((label[1],label[2],num))
                assert not test, ('primitive mismatch',n,m,len(test))
                dynkin_test(defect,n)
                self.lower(n,m,forms,rhs,scale/den)
                self.count+=len(rows)
                cases+=1
            print('weight',n,'cases',cases,'primitive coordinates',len(L),
                  'elapsed',round(monotonic()-start,2),flush=True)
        assert not self.pure, ('product remainder',self.pure)
        print('Verified',self.count,'row uses. Remainder is exactly zero.')

    def lower(self,n,m,forms,rhs,scale):
        # Common denominator n*d^2.  A product has at most one large factor.
        d=self.small.d
        P,H=self.small.P,self.small.H
        dest=defaultdict(int)
        out=defaultdict(int)
        def pair(u,v,c,kind):
            right=P if kind==0 else H
            if len(u)>4:
                for j,y in right[v].items():
                    dest[(tuple(sorted(m+j)),0,u)]+=d*c*y
            elif len(v)>4:
                for j,y in P[u].items():
                    dest[(tuple(sorted(m+j)),kind,v)]+=d*c*y
            else:
                for j,x in P[u].items():
                    for k,y in right[v].items():
                        idx=tuple(sorted(m+j+k))
                        if parity(idx)==1:out[idx]+=c*x*y
        # Replace P_n - H_n by the terms of P H with shorter words.
        for w,c in forms.items():
            for i in range(1,n):pair(w[:i],w[i:],(n-i)*c,1)
        for u,v,c in rhs:pair(u,v,n*c,0)
        factor=scale/(n*d*d)
        for (j,k,w),x in dest.items():
            if x:add(self.state[len(w)][j][k],{w:x},factor)
        add(self.pure,{m:z for m,z in out.items() if z},factor)

def verify(path):
    with gzip.open(path,'rt',encoding='ascii') as f:
        records=iter(json.load(f))
    def supply(n,m,t):
        a,b,den,data=next(records)
        assert a==n and tuple(b)==m
        rows=[]
        for r in data:
            label=(r[0],)+tuple(tuple(map(int,w)) for w in r[1:-1])
            rows.append((label,r[-1]))
        return den,rows
    Reduce().run(supply)
    assert next(records,None) is None

if __name__=='__main__':
    verify(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("cubic8.json.gz"))

"""Integer checks for the logarithmic-time window theorems."""
from fractions import Fraction as F
from itertools import combinations
from random import Random


def first(n,x,L):
    y=z=x
    out=[]
    bits=0
    for m in range(n+1,n+L+1):
        D=m+1-2*y
        y=2*y-m*(D<=0)
        z=2*z%m
        bits=2*bits+(D<=0)
        if D>0:
            assert all(d!=1 for t,d in out)
            assert (D==1)==(z==0)
            out.append((m,D))
    return out,bits


def audit():
    count=tuples=cylinders=0
    for n in range(2,301):
        a=n.bit_length()-1
        for x in range(1,n+1):
            p,A=first(n,x,a)
            assert n*A<(x<<a)<n*(A+1)+(2<<a)
            count+=1
            for i,(t,d) in enumerate(p):
                S=W=0
                for m,e in p[i+1:]:
                    H=m-t
                    S=(S<<(m-prev) if S else 0)+1
                    W=(W<<(m-prev) if W else 0)+H
                    prev=m
                    assert ((d+1)<<H)==t*S+W+e+1
                    assert (t+(W+e+1)*pow(S,-1,1<<H))%(1<<H)==0
                    if n==1<<a:
                        assert n*(e+1)>=(n-a*(d+1))*(1<<H)
                    tuples+=1
        if a>=2:
            K=a-2
            for B in range(1<<K):
                x=(n*B>>K)+3
                assert 1<=x<=n and first(n,x,K)[1]==B
                cylinders+=1
    print("starts, pairs, cylinders",count,tuples,cylinders)


def exponent(m,d,alpha):
    p,q=alpha.numerator,alpha.denominator
    assert d**q<=m**p<=(64*d)**q


def gaps(a,alphas):
    return [((1-f)*(a+1)).__ceil__()+2 for f in alphas]


def write_word(n,alphas,prefix):
    a=n.bit_length()-1
    l=gaps(a,alphas)
    K=a-3
    free=K-1-sum(l)
    assert free>=0 and 0<=prefix<1<<free
    B=prefix
    indices=[]
    t=n+free+1
    for h in l:
        B=(B<<h)+(1<<(h-1))-1
        indices.append(t)
        t+=h
    B<<=1
    x=(n*B>>K)+3
    p,W=first(n,x,K)
    assert W==B
    vals=[(m,d) for m,d in p if m>=indices[0]]
    assert len(vals)==len(l)+1 and vals[-1][0]==t
    for (m,d),pos,alpha in zip(vals,indices,alphas):
        assert pos==m
        exponent(m,d,alpha)
    return n,x,vals


def table(a,alphas,w):
    N=1<<a
    l=gaps(a,alphas[:-1])
    H=sum(l)
    assert H+1<=a
    S=W=t=0
    for h in l:
        t+=h
        S=(S<<h)+1
        W=(W<<h)+t
    q=2<<H
    residue=(-(W+w)*pow(S-(1<<H),-1,q)-1)%q
    n=N+residue
    assert N<=n<2*N
    v=((n+1)*S+W+w)>>H
    x=(n+3-v)//2
    p,_=first(n,x,a)
    assert p[0]==(n+1,v-1) and p[len(alphas)-1]==(n+1+H,w-1)
    for (m,d),alpha in zip(p,alphas):
        exponent(m,d,alpha)
    assert all(p[i][1]>p[i+1][1] for i in range(len(alphas)-1))
    return n,x,p[:len(alphas)]

def tests():
    rng=Random(263)
    num=0
    for a in [64,80,100,128,256,500]:
        for alphas in [[F(5,6),F(2,3)],[F(9,10),F(4,5),F(7,10)]]:
            free=a-4-sum(gaps(a,alphas))
            for j in range(30):
                n=(1<<a)+rng.randrange(1<<a)
                write_word(n,alphas,rng.randrange(1<<free))
                num+=1
    special=0
    for a in [64,96,128,256,512]:
        for alphas in [[F(3,4),F(1,4)],[F(3,4),F(1,8)],[F(5,6),F(2,3),F(0)]]:
            if alphas[-1]==0:
                example=table(a,alphas,2)
                if a==64:print("terminal example",example)
                special+=1
            else:
                seen=set()
                L=1<<(a*alphas[-1].numerator//alphas[-1].denominator)
                for w in range(L//4,min(L//2,L//4+50)+1):
                    n,x,p=table(a,alphas,w)
                    assert n not in seen
                    seen.add(n)
                    special+=1
    eq=0
    for h in range(6,70):
        for p in (3,4,5,6,7):
            a=h*p
            n=1<<a
            x=(n+2-(1<<(a-h)))//2
            v,_=first(n,x,a)
            assert v[:2]==[(n+1,1<<(a-h)),(n+h+1,(1<<h)-h-2)]
            exponent(*v[0],F(p-1,p))
            exponent(*v[1],F(1,p))
            eq+=1
    print("prescribed words, ending classes, critical pairs",num,special,eq)


if __name__=="__main__":
    audit()
    tests()
    print("ok")

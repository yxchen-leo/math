"""Integer verification of the four simultaneous short columns at 2^(2^s)."""
from random import Random


def words(L):
    for w in range(1<<L):
        if all(32*(w%(1<<j))<21*(1<<j) for j in range(1,L+1)):
            yield w


def bits(w,L):
    return [(w>>i)&1 for i in reversed(range(L))]


def finite():
    allowed=list(words(9))
    assert len(allowed)==74
    good=set()
    for A in allowed:
        for B in allowed:
            for p in range(-4,3):
                P=p
                w=0
                for j,b,c in zip(range(-4,5),bits(A,9),bits(B,9)):
                    P=2*P-j*b-c
                    w=2*w+j*c
                    if not min(0,j)<P<max(0,j)+3:
                        break
                else:
                    good.add((A,B,p,P,w))
    assert len(good)==22
    print("allowed words, admissible pairs and carries:",len(allowed),len(good))
    y=sorted({(format(B,'09b'),w) for A,B,p,P,w in good})
    print("second column and weight:",y)
    assert sorted({w for A,B,p,P,w in good})==[0,4,6,8]
    sums={Z+W for Z in allowed for W in allowed}
    assert max(r for r in sums if r<512)==495
    assert not any(497<=r<=511 for r in sums)
    assert max(sums)+8+7<1024
    print("largest sum below 512:",max(r for r in sums if r<512))


def direct():
    count=checks=0
    rng=Random(177356)
    for l in range(2,10):
        a=1<<l
        N=1<<a
        if 2*a+6>=N:
            continue
        n=N-a-5
        for x in [1,n,n//2]+[rng.randint(1,n) for _ in range(120)]:
            y={n:x}
            b={}
            d={}
            for t in range(n+1,N+2*a+5):
                d[t]=t+1-2*y[t-1]
                b[t]=int(d[t]<=0)
                y[t]=2*y[t-1]-t*b[t]
                assert 1<=y[t]<=t
            def block(t,h):
                v=0
                for j in range(1,h+1):
                    v=2*v+b[t+j]
                return v
            for j in range(-5,5):
                t=N+j
                P=y[t]-block(t,a)
                Q=y[t+a]-block(t+a,a)-block(t+a,l)
                assert min(0,j)<P<max(0,j)+3
                assert min(0,j)<Q<max(0,j)+4
                if j>-5:
                    assert P==2*p-j*b[t]-b[t+a]
                    assert Q==2*q-j*b[t+a]-b[t+2*a]-b[t+a+l]
                p,q=P,Q
                checks+=1
            assert any(32*y[N+j+s]>=21*(N+j+s+1)
                       for j in range(-5,5) for s in (0,a,2*a,a+l))
            assert any(0<32*d[t]<=11*(t+1) for t in d)
            count+=1
    print("actual paths, joint carry checks:",count,checks)


if __name__=="__main__":
    finite()
    direct()

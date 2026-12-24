"""Exact tests of center locking, sharp constants and genuine first hits."""
from math import gcd
from random import Random


def sigma(a):
    return sum(i<<i for i in range(a.bit_length()) if a>>i&1)


def signed(n,x,l):
    y = x
    for t in range(n+1,n+l+1):
        u = 2*y
        d = t+1-u
        y = u-t if u>t else u
        yield (t,d,int(u>t))


def arc(m,t,ds):
    A = 0
    for i in range(m+1,t):
        A = 2*A+1-ds[i][1]
    A = 2*A+1
    u,v = ds[m][0]+1,ds[t][0]+1
    assert (u<<(t-m)) == t*A-sigma(A)+v
    return A


def center_trial(P,Q,a,j,v,eps):
    U = P<<a
    m = U//Q+j
    C = max(abs(Q*(m+1)-U),abs(Q*(m+a)-U))
    W = ((U-1)//(Q*v+1)-C)//Q-1
    if W<1 or m<v or (eps<0 and v==1):
        return 0,0,0
    x = v if eps==1 else m+2-v
    count = tie = 0
    cand = None
    if v%P==0:
        b = (v&-v).bit_length()-1
        h = a-b
        A = Q*(v>>b)//P
        assert U*A == Q*(v<<h)
        cand = h
        expected = eps*(1+(m+h)*A-U*A//Q-sigma(A))
    for t,d,_ in signed(m,x,a):
        if abs(d)<=W:
            count += 1
            assert t-m==cand
        if t-m==cand:
            assert d==expected
            if Q==1:
                hit = (A==1 and t==U and eps==1) or (eps==-1 and
                      ((A==1 and t==U-2) or (A==3 and t==U)))
                assert (d==1)==hit
                assert (d==0)==(A==1 and t==U-1)
                tie += d==0
    assert count<=1
    return 1,count,tie


def centers():
    total = ready = ties = 0
    rng = Random(177356)
    for a in range(5,19):
        for Q in (1,3,5,7):
            for P in (1,3,5,7,9,11):
                if gcd(P,Q)!=1:
                    continue
                for _ in range(128):
                    v = rng.randint(1,1<<min(8,a-2))
                    j = rng.randint(-2*a, a)
                    for eps in (1,-1):
                        z,r,h = center_trial(P,Q,a,j,v,eps)
                        total += z
                        ready += r
                        ties += h
        for j in range(-2*a,1):
            for i in range(a):
                for w in (1,3,5,7):
                    for eps in (-1,1):
                        z,r,h = center_trial(1,1,a,j,w<<i,eps)
                        total += z
                        ready += r
                        ties += h
    print('center blocks, small values, integral-center ties:',total,ready,ties)


def test_three(m,t,T,ds):
    u,v,w = (ds[i][0]+1 for i in (m,t,T))
    assert min(u,v,w)>=2
    h,k = t-m,T-t
    A,B = arc(m,t,ds),arc(t,T,ds)
    small = (u*v*max(v,h+k-1+w)<<max(h,k))<=(m+1)*(t+1)
    aligned = (u*B<<h)==(v*A<<k)
    assert aligned or not small
    eq = False
    if aligned:
        assert (u<<h)>(m+1)*A
        # Divide both sides of 2^v v > 2Z by v, avoid large powers.
        assert v>k+2 or (B<<v)>(2<<k)
        if w==2:
            assert v>k+2 or (B<<v)>=(3<<k)
            eq = v<=k+2 and (B<<v)==(3<<k)
            assert eq==(A==1 and B==3)
            if v<=k+2 and (B<<v)<(4<<k):
                assert v==k and T==t+k and 3*T==(k<<k)
    return small,aligned,eq


def ordinary():
    total = common = same = hits = 0
    for n in range(2,80):
        for x in range(1,n+1):
            ds = {t:(d,b) for t,d,b in signed(n,x,75)}
            pos = [t for t in ds if ds[t][0]>0]
            for m,t,T in zip(pos,pos[1:],pos[2:]):
                small,al,eq = test_three(m,t,T,ds)
                common += small
                same += al
                hits += eq
                total += 1
    print('ordinary triples, size condition, common center, equality:',total,common,same,hits)


def trace(times,states,last_hit,equality=True):
    m,T = times[0],times[-1]
    n = m-1
    x = (m+2-states[0])//2
    assert 1<=x<=n
    assert all(a>b for a,b in zip(states,states[1:]))
    ds = {t:(d,b) for t,d,b in signed(n,x,T-n)}
    assert [ds[t][0]+1 for t in times]==states
    y = x
    for t in range(m,T+1):
        assert y>0 and t+1-2*y==ds[t][0]
        y = (2*y)%t
    assert (y==0)==last_hit
    for i in range(len(times)-2):
        small,aligned,eq = test_three(*times[i:i+3],ds)
        assert small and aligned and (eq==(last_hit and equality and i==len(times)-3))
    return T-n


def families():
    s1 = s2 = s3 = cases = 0
    for k in range(27,243,3):
        T = (k//3)<<k
        for h in (k-2,k-2*(k//4), k-2*(k//3)):
            t = T-k
            s1 += trace([t-h,t,T],[(k//3)<<(k-h),k,2],True)
    for s in range(4,10):
        B = (1<<s)+1
        v = 2*B
        k,h = v+s-1,v-2
        Z = 1<<(k+1)
        t = Z-v
        s2 += trace([t-h,t,Z+s-1],[1<<(s+2),v,B-s],False)
    for c in range(6,14,2):
        A = ((1<<c)+2)//6
        k = 3*(c*A-sigma(A))//2
        T = (k//3)<<k
        t = T-k
        m = t-k+c
        for frac in (2,3,4):
            g = 2*((k*(frac-1)//frac)//2)
            y = (k//3)*A<<(k-g)
            u = (k//3)<<c
            assert (2*k-c)*A+sigma(A)==u
            s3 += trace([m-g,m,t,T],[y,u,k,2],True)
            cases += 1
            if frac==2:
                print('three descents c,k,g,first bit-length,remaining D:',
                      c,k,g,(y-1).bit_length(),[u-1,k-1,1])
    print('direct modulo steps for 3, 2 and four-point cases, latter count:',s1,s2,s3,cases)


if __name__=='__main__':
    centers()
    ordinary()
    families()

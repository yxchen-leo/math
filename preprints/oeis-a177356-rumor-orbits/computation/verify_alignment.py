"""Exact signed alignment checks on short and large dyadic blocks."""
from random import Random


def sigma(a):
    return sum(j<<j for j in range(a.bit_length()) if (a>>j)&1)


def run(a,j,v,s=1):
    n = 1<<a
    t = n+j
    d = s*(t+2-2*v)
    w = []
    for h in range(1,a+1):
        w.append(d)
        d = 2*d+(t+h if d<=0 else -t-h)
    return w,d


def check(a,j,v):
    n = 1<<a
    q = j+a
    assert (2*q+1)*v<n
    b = (v & -v).bit_length()-1
    odd = v>>b
    ell = a-b
    expect = (j+ell)*odd-sigma(odd)+1
    p, d0 = run(a,j,v)
    r, d1 = run(a,j,v,-1)
    assert min(abs(d)-l-j for l,d in enumerate(p,1))>=1
    assert p[ell-1] == expect
    assert p == [-u for u in r] and d0 == -d1
    u = q*v-sigma(v-1)+2
    assert d0==-(n+q+2-2*u)
    assert u == (expect+1)<<b
    upper = n//(v+1)-q-1
    if upper >= 1:
        assert all(i==ell or abs(d)>upper for i,d in enumerate(p,1))
    if 2*(j+2*a+2)**2*v<n:
        z,_ = run(a,q,u)
        assert any(0<e<=(j+2*a+2)**2*v for e in z)
        return True
    return False


def trials():
    checks = both = 0
    for a in range(4,16):
        n = 1<<a
        for j in range(15):
            for v in range(1,(n-1)//(2*(j+a)+1)+1):
                both += check(a,j,v)
                checks += 1
    rng = Random(177356)
    for a in (21,32,63,64,100,256,512,1024):
        n = 1<<a
        for _ in range(250):
            j = rng.randint(0,a*a)
            l = (n-1)//(2*(j+a)+1)
            if l < 2:
                continue
            d = rng.randrange(l.bit_length()-1)
            v = rng.randint(1,l>>d)<<d
            both += check(a,j,v)
            checks += 1
    print("blocks, two-block smallness:",checks,both)
    for a in (32,64,128,256,512,1024,2048,4096,8192):
        n = 1<<a
        W = 1<<(a//2)
        B = a*a+2
        j = 0
        v = 1
        count = 0
        positive = []
        expected = []
        while (B+W+1)*(v+1)<=n and B*v<W:
            i = j//a
            b = (v & -v).bit_length()-1
            ell = a-b
            d = (j+ell)*(v>>b)-sigma(v>>b)+1
            assert d>j+ell and d<W
            expected.append((j+ell, (-1)**i*d))
            if i%2==0:
                positive.append((j+ell,d))
            count += 1
            v = (d+1)<<b
            assert (v&-v) >= 1<<b
            j += a
            assert j<=B
        print("a, length, hits of [1,sqrt N], first two, last hit bit-length:",
              a,j,len(positive),positive[:2],positive[-1][1].bit_length() if positive else None)
        if a==8192:
            direct = []
            y = 1
            prev = 0
            for h in range(1,j+1):
                t = n+h
                u = y+y
                d = t+1-u
                if abs(d)<=W:
                    assert abs(d)>prev
                    prev = abs(d)
                    direct.append((h,d))
                y = u%t
                assert y>0
            assert direct==expected
            assert len(direct)==211 and len(positive)==106
            print("Direct modulo cross-check, steps and all signed returns:",j,len(direct))


if __name__ == "__main__":
    trials()

"""Check the exact block, direction, carry, and counting formulas with integers."""
from collections import Counter
from random import Random

rng = Random(177356)


def sigma(v):
    return sum(j << j for j in range(v.bit_length()) if v & (1 << j))


def ord2(value):
    assert value != 0
    return (value & -value).bit_length()-1


def trace(a,x,h):
    n = 1 << a
    values, runs, ds, w = [x], [0], [None], [0]
    for i in range(1,h+1):
        t = n+i
        d = t+1-2*values[-1]
        b = int(d <= 0)
        values.append(2*values[-1]-b*t)
        ds.append(d)
        runs.append(runs[-1]+1 if b == (w[-1] & 1) else 1)
        w.append(2*w[-1]+b)
        assert abs(d)+1 == (values[-1] if b else t+2-values[-1])
    return values,runs,ds,w


def first_part():
    checked = pairs = exact = 0
    for a in range(3,15):
        n = 1<<a
        x0 = range(1,n+1)
        data = {x:trace(a,x,a) for x in x0}
        for r in range(a):
            for L in range(2,min(a,9)):
                groups = {}
                mask = sum(1<<d for d in range(1,L) if (r-d)&1)
                for x in x0:
                    y,_,_,word = data[x]
                    b,c = divmod(x-1,1<<(a-r))
                    rotation = (c << r)+b
                    u = word[r]
                    p = b-u
                    assert 0 <= p <= 2
                    assert y[r] == (1<<r)*(c+1)+n*p-r*u+sigma(u)
                    checked += 1
                    key = rotation&~mask,p,u>>L
                    if key in groups:
                        v,z = groups[key]
                        assert ord2(y[r]-z)==ord2(v-rotation)
                        assert abs(y[r]-z)<=(a+4)*(1<<L)
                        pairs += 1
                    groups[key] = rotation,y[r]
    for a in list(range(8,130))+[192,256,384,512,768,1024]:
        n = 1<<a
        j = 0
        while 2*((j+1)*a+2)**(j+1)<n:
            j += 1
        if not j:
            continue
        y = 1
        hit = []
        for i in range(j):
            t = n+i*a
            v = y if i%2==0 else t+2-y
            assert 2*((i+1)*a+2)*v<n
            for l in range(1,a+1):
                d = t+l+1-2*y
                y = 2*y-(t+l)*(d<=0)
                c,r = divmod(v-1,1<<(a-l))
                # Recompute the linear fee incrementally from the digit before it.
                if l==1:
                    fee = 0
                fee = 2*fee+(c&1)*(i*a+l)
                if l==a or a<31:
                    assert fee==(i*a+l)*c-sigma(c)
                u = (r+1)*(1<<l)-fee
                assert u == (y if i%2==0 else t+l+2-y)
                assert abs(d)>=a+1
                if abs(d)==a+1:
                    hit.append((i*a+l,d))
                exact += 1
        assert hit==[(a,a+1)]
    print("rotation, paired valuation, segment minimum checks",checked,pairs,exact)


def carry_checks():
    goodness = stable = final_checks = 0
    for a in (48,64,80,96,128,192,256,384):
        n = 1<<a
        H = 10*a
        for L in (6,8,10,12,14,16):
            p = 1<<L
            limit = n//(32*(H+2)*p*p)
            if limit < 4:
                continue
            for sample in range(160):
                i = rng.randrange(1,10)
                r = rng.randrange(a)
                q = i*a+r
                d = rng.choice([j for j in range(1,L) if (j-r)&1])
                if (1<<d)>limit:
                    continue
                R = rng.randrange(1,min(1+(limit>>d),1<<18)) | 1
                R <<= d
                if R>limit:
                    continue
                m = n+q-a
                y = rng.randrange(1,m-R+1)
                u,v = y,y+R
                A,B = 0,0
                valid = True
                for l in range(1,a+1):
                    bu,bv = 2*u>m+l,2*v>m+l
                    u,v = 2*u-(m+l)*bu,2*v-(m+l)*bv
                    A,B = 2*A+bu,2*B+bv
                    if l <= a-L-2 and min(u,m+l+2-u)<=n//p:
                        valid = False
                assert n*(y-A)==q*A-sigma(A)+u
                assert n*(y+R-B)==q*B-sigma(B)+v
                if not valid:
                    continue
                h = L+(R-1).bit_length()+2
                assert (A>>h)==(B>>h)
                assert abs(q*(B-A)-sigma(B)+sigma(A))*4*p<n
                assert abs(R+A-B)<=1
                assert (B-A)%p!=0
                goodness += 1
                if (A%p in (0,p-1)) or (B%p in (0,p-1)):
                    final_checks += 1
                if min(u,m+a+2-u,v,m+a+2-v)>n//p:
                    assert B-A==R
                    assert ord2(v-u)==d
                    assert abs(v-u)<=(H+16*p)*R
                    stable += 1
    print("common prefix, carry, one constant tail checks",goodness,stable,final_checks)


def finite_counts():
    records = []
    for a in (10,12,14,16):
        n = 1<<a
        H = 3*a+5
        dvals = []
        lengths = Counter()
        for x in range(1,n+1):
            _,ll,dd,_ = trace(a,x,H)
            dvals.append(min(map(abs,dd[1:])))
            lengths[max(ll)] += 1
        records.append((a,H,sum(d<=1 for d in dvals),
                        sum(d*d<=n for d in dvals),max(dvals)))
        assert sum(lengths.values()) == n
    print("a, length, |D|<=1, |D|<=sqrt(N), max of minima",records)
    for a in (64,128,256,512,1024,2048,4096,8192,16384,32768,65536):
        L = (a**4).bit_length()-1
        p = 1<<L
        n = 1<<a
        def cert(H):
            return 32*(H+2)*p**3*(a+4)*(H+16*p)**(H//a) <= n
        l, r = 0,a*a
        while r-l>1:
            m = (r+l)//2
            if cert(m):
                l = m
            else:
                r = m
        if l>=a:
            assert cert(l) and not cert(l+1)
            print("finite bound",a,l-L,12*l/(1<<((L-1)//2)))
    return records


if __name__=="__main__":
    first_part()
    carry_checks()
    finite_counts()

"""Small primes forced in any u for which P_(4u) is powerful, or for
which C_(2^a u) is powerful, where C_i + P_i sqrt(2) = (1+sqrt(2))^i.
Each certificate consists only of pairs (p, g) and is independently
replayable without tracing the proposal algorithm. Odd primes only.
"""
from math import isqrt
from pathlib import Path
from hashlib import sha256
from array import array
import sys, argparse, json, gzip


def fast(k,m):
    """C_k, P_k modulo m."""
    x,y,s=1,0,1
    for bit in bin(k)[2:]:
        x,y=(2*x*x-s)%m,(2*x*y)%m
        if bit=='1':
            x,y,s=(x+2*y)%m,(x+y)%m,-1
        else:s=1
    return x,y


def power(k,m):
    """Independent multiplication in Z[sqrt(2)]."""
    r,s,a,b=1,0,1,1
    while k:
        if k%2:
            r,s=(r*a+2*s*b)%m,(a*s+b*r)%m
        a,b=(a*a+2*b*b)%m,(2*a*b)%m
        k//=2
    return r,s


def divisors(D,p,forced):
    g=1
    while not p%2:p//=2
    while p>1:
        q=D[p//2] or p
        if forced[q//2]:g*=q
        while not p%q:p//=q
    return g


def propose(B,a):
    assert 4<=B<=1000000000
    n=B//2+1
    D=array('H',[0])*n
    for p in range(3,isqrt(B+1)+1,2):
        if D[p//2]:continue
        first=p*p//2
        D[first::p]=array('H',[p])*len(range(first,n,p))
    f=bytearray(n)
    pairs=[]
    for p in range(3,B+1,2):
        if D[p//2]:continue
        j=p-(1 if p%8 in (1,7) else -1)
        if a and j%(1<<(a+1)):continue
        g=divisors(D,j,f)
        if a:
            g*=1<<a
            v=fast(g,p*p)[0]
        else:
            g*=min(4,j&(-j))
            v=fast(g,p*p)[1]
        if v and v%p==0:
            f[p//2]=1
            pairs.append([p,g])
    return pairs


def balanced(fs):
    """Multiply by pairs to keep bignum costs low."""
    while len(fs)>1:
        fs=[fs[i]*fs[i+1] for i in range(0,len(fs)-1,2)]+([fs[-1]] if len(fs)%2 else [])
    return fs[0] if fs else 1


def verify(B,a,rows):
    assert 4<=B<=1000000000 and 0<=a<=48
    comp=bytearray(B+1)
    for k in range(2,isqrt(B)+1):
        if not comp[k]:
            comp[k*k::k]=bytes([1])*((B-k*k)//k+1)
    prev=2
    counts={}
    for p,g in rows:
        assert prev<p<=B and not comp[p] and g>=1
        prev=p
        odd=g
        if a:
            assert g%(1<<a)==0
            odd=g>>a
        else:
            assert g%8
            while not odd%2:odd//=2
        assert odd%2==1
        # Check by trial division that g has only previously forced odd
        # primes, once each, times an allowed power of two.
        h=0
        d=3
        while d*d<=odd:
            if odd%d==0:
                assert d in counts
                h=max(h,counts[d])
                odd//=d
                assert odd%d
            d+=2
        if odd>1:
            assert odd in counts
            h=max(h,counts[odd])
        v=power(g,p*p)[0 if a else 1]
        assert v%p==0 and v
        counts[p]=h+1
    U=balanced(list(counts))
    bits=U.bit_length()
    # For U>1 use the top 16 bits only to reduce the display size.
    return dict(bound=B,mode='C' if a else 'P',a=a,count=len(rows),
                first=rows[:12],last=rows[-3:],bits=bits,
                high=U>>max(0,bits-16),depth=max(counts.values(),default=0),
                product_mod_1e9p7=U%1000000007)


if __name__=='__main__':
    if not __debug__:sys.exit('Assertions are required')
    ap=argparse.ArgumentParser()
    ap.add_argument('cert',type=Path)
    ap.add_argument('--build',type=int,metavar='PRIME_LIMIT')
    ap.add_argument('--a',type=int,default=0)
    args=ap.parse_args()
    if args.build:
        assert 0<=args.a<=48
        obj=[args.build,args.a,propose(args.build,args.a)]
        data=json.dumps(obj,separators=(',',':')).encode('ascii')
        args.cert.write_bytes(gzip.compress(data,compresslevel=4,mtime=0))
        del obj,data
    data=gzip.decompress(args.cert.read_bytes())
    values=verify(*json.loads(data))
    values['sha256']=sha256(data).hexdigest()
    print(json.dumps(values))

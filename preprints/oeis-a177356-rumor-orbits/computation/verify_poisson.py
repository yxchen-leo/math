"""Finite checks for the Fourier, first occurrence and overlap arguments.
Probability counts in block() have integer numerators and dyadic denominators.
The last float conversion is for printing only.
"""
from collections import defaultdict
from cmath import exp
from math import pi
from verify_lift import sig


def classes(a, d=-2):
    P=1<<a
    table=defaultdict(list)
    for A in range(1,P,2):
        u=(sig(A)+d)*pow(A,-1,P)%P
        table[u].append(A>>1)
    return table


def fourier():
    cases=0
    for a in range(2,11):
        N=1<<a
        for c in (-2,0,1,5):
            C=classes(a,c)
            weights=[exp(2j*pi*u/N) for u in range(N)]
            for w in range(1,N,2):
                z=sum(len(v)*weights[w*u%N] for u,v in C.items())/(N//2)
                assert abs(z)<=exp(-pi*pi*(a//2-1)/288).real+1e-10
                cases+=1
    return cases


def block(a):
    N=1<<(a-1)
    L=a-1
    Q=classes(a)
    Q={u:v for u,v in Q.items() if u>=N}
    M=sum(map(len,Q.values()))
    if a%2==0:
        assert 2*M==N
    assert all(q%2==0 for q in Q)
    # Words of length L for endpoint q occupy positions q-L ... q-1.
    safe={N-L:1}
    first={}
    overlaps=[0,0]
    for q in range(N-L+1,2*N):
        F={}
        for w in Q.get(q,[]):
            cnt=safe[q-L]
            for h in range(1,L):
                if q-h not in first:
                    continue
                l=L-h
                mask=(1<<l)-1
                key=w>>h
                prev=first[q-h]
                # Index by the shared bits; computed on demand below.
                same,other,weight=prev[l].get(key,(0,0,0))
                overlaps[0]+=same<<(L-h)
                overlaps[1]+=other<<(L-h)
                cnt-=weight
            assert cnt>=0
            F[w]=cnt
        if F:
            maps=[{} for _ in range(L)]
            for l in range(1,L):
                for w,c in F.items():
                    u=w% (1<<l)
                    x,y,z=maps[l].get(u,(0,0,0))
                    maps[l][u]=(x+1,y,z+c)
                    x,y,z=maps[l].get(u^1,(0,0,0))
                    maps[l][u^1]=(x,y+1,z)
            first[q]=maps
        safe[q]=2*safe[q-1]-sum(F.values())
        assert 0<=safe[q]<=2*safe[q-1]
        first.pop(q+1-L,None)
        safe.pop(q-L,None)
    den=1<<(N+L-1)
    none=safe[2*N-1]
    if a<=5:
        def ok(word):
            return all((word>>(2*N-1-q))%N not in row for q,row in Q.items())
        assert sum(ok(word) for word in range(den))==none
    return M/N,none/den,overlaps[0]/(N*N),overlaps[1]/(N*N)


def check_original():
    ncases=0
    for n in range(2,48):
        for x in range(1,n+1):
            V=n+2-x
            A=1
            y=x
            s=n+3
            for q in range(n+1,n+160):
                D=q+1-2*y
                c=int(D>0)
                assert q*A-sig(A)+2==s==(V<<(q-n))+1-D
                if q-n>=q.bit_length():
                    assert (D==1)==(s%(1<<q.bit_length())==0)
                    ncases+=1
                s=2*s+(2*c-1)*q-1
                y=2*y-q*(1-c)
                A=2*A+2*c-1
    return ncases


def check_count():
    count=0
    for a in range(3,10):
        N=1<<a
        for k in range(a,2*a):
            if N<=k+1:
                continue
            C=classes(k,0)
            for q in range(max(N,k+2),2*N):
                n=q-k
                seeds=set()
                for w in C.get(q%(1<<k),[]):
                    A=2*w+1
                    x=(q*A-sig(A))>>k
                    bad=False
                    for j in range(1,k+1):
                        u=A%(1<<j)
                        y=(q*u-sig(u))>>j
                        if y>=q-j+(j==k):
                            B=(1<<j)-u
                            assert q*B-sig(B)+2 in (1<<j,2<<j)
                            bad=True
                    if not bad:
                        assert x not in seeds and 1<=x<=n
                        seeds.add(x)
                exact=set()
                for x in range(1,n+1):
                    z=x
                    for t in range(n+1,q+1):
                        z=(2*z)%t
                        if z==0:
                            if t==q:
                                exact.add(x)
                            break
                assert exact==seeds
                count+=1
    return count


if __name__=="__main__":
    print("orbit tests",check_original(),"Fourier tests",fourier(),"terminal counts",check_count(),flush=True)
    print("a, mean, prob zero, overlap, overlap after flipping")
    for a in (3,4,5,6,7,8,9,10,12,14,16,18):
        print(a,*("%.10g"%v for v in block(a)),flush=True)

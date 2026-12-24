"""Discharge the exceptional order-9 neighborhoods in the order-68 calculation."""
from verify68high import *
import losscheck
EIGHT=sorted(g for g in graphs(8) if min(map(int.bit_count,g))>=2 and blocked(g))
SHAPE2=(448,416,336,304,140,74,37,19,15)
SPECIAL= (1,2,1,1,0,0,0,1,1)
def phi(g):
    a=[0]*(1<<len(g))
    for i in range(1,len(a)):
        j=i.bit_length()-1
        t=i^(1<<j)
        a[i]=a[t]+3-2*(t&g[j]).bit_count()
    return a
@cache
def payable(g):
    # Degree-two locations, excluding common neighbors of two degree-four vertices
    return sum(1<<i for i,e in enumerate(g) if e.bit_count()==2 and not all(g[j].bit_count()==4 for j in bits(e)))
@cache
def lower(g,paid=0,credit=0):
    a=phi(g)
    a=[b-(m&paid).bit_count()+(m&credit).bit_count() for m,b in enumerate(a)]
    assert min(a)>=0,(g,paid,credit,min(a))
    return tuple(min(a[m] for m in range(1,len(a)) if not m>>j&1) for j in range(len(g)))
def two(g):
    for m in range(1<<(len(g)-1)):
        R=[(x,y)for x,y in pairs(g) if not (m>>x^m>>y)&1]
        if len(R)==2:yield R

@cache
def baseline10():
    ans={2:0,3:1,4:2}
    for d in (4,5,6):
        for G in {canonical(h) for h in losscheck.profiles(10,15,d) if losscheck.cuts(h)}:
            assert all(lower(G)[j]>=ans.get(x.bit_count(),0) for j,x in enumerate(G))
    return ans

def relax(P,trace=False):
    out=[]
    for j,w,x in P:
        g=j
        Q=[]
        for i,v in enumerate(w):
            d=g[i].bit_count()
            u=sorted(w[t]for t in bits(g[i]))
            if v==2:
                q=baseline10()[d]
            elif not v:
                q=min([lower(h,payable(h))[l] for h in EIGHT for l,r in enumerate(h)
                   if r.bit_count()==d and ((payable(h)>>l&1)==(x==i))]+[100])
            else:
                q=100
                for k,z,y in P:
                    h=k
                    for l,r in enumerate(h):
                        if z[l]!=1 or r.bit_count()!=d or sorted(z[t]for t in bits(r))!=u:continue
                        q=min(q,lower(h,0,1<<y)[l])
            Q.append(q)
        if 100 in Q:continue
        if any(sum(Q[i]for i in set(sum(R,())))>=7 and min(sum(Q[i]for i in e) for e in R)>0 for R in two(g)):continue
        out.append((j,w,x))
        if trace:print(j,''.join(map(str,w)),x,Q)
    return out


@cache
def styles(d,b):
    ans=set()
    for a in range(6):
        for g in range(min(a,5-b)+1):
            for q in range(min([10,9,8,5,2,0][a],12-d-a)+1):
                # Every Q-column uses a supported edge. p>=8+b, but f may exceed
                # 8+b. Only g and the total number of columns are used here.
                ans.add((2*(a+g)+q,g,a,q))
    return tuple(sorted(ans,reverse=True))

def eightrowcap(g,w):
    # At m=8, epsilon>=2 would require 168. Q-columns are shared.
    A=[styles(h.bit_count(),b) for h,b in zip(g,w)]
    top=sum(L[0][0] for L in A)
    assert top<=168
    if top<168:return
    U=[{q for u,p,a,q in L if u==L[0][0]}for L in A]
    assert any(v=={5} and sum(bool(max(U[j])) for j in bits(g[i]))<=2 and
               all(a==3 for u,p,a,q in A[i] if u==A[i][0][0]) for i,v in enumerate(U))

def main():
    assert len(EIGHT)==7
    for h in EIGHT:
        assert payable(h).bit_count()==24-sum(map(int.bit_count,h))
        lower(h,payable(h))
    baseline10()
    for t in (34,36,38,40):
        assert not any(blocked(h) for h in shapes(9,t,45))
    P=[(EXCEPTION,RESIDUAL,0)]
    D=Counter()
    def collect(g,w,eight,low):
        D['left']+=1
        eightrowcap(g,w)
        if w.count(0)<3:return
        D['three_low']+=1
        can=[x for x in sorted(low) if g[x].bit_count()==2 and all(
             payable(f)>>j&1 for f,j,L in low[x])]
        if not can:
            assert (g,w) in ((EXCEPTION,SPECIAL),(SHAPE2,(0,0,0,0,1,1,1,1,3)))
            D['special']+=1
            return
        D['recipient']+=1
        if max(w)<=2:P.append((g,w,can[0]))
    search(9,28,7,collect)
    assert D==Counter(left=64,three_low=38,recipient=36,special=2),D
    print('locations',D,flush=True)
    assert len(P)==31,len(P)
    for goal in (2,0):
        P=relax(P,True)
        print('remaining links',len(P),flush=True)
        assert len(P)==goal
    print('verified',flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions are required')
    main()


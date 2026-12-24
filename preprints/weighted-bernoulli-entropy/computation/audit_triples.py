"""Check exact identities of the three-representation argument.

An expression u + sum v_l log(l) is stored in a Counter. Here l is prime,
and index 1 contains u. Equalities are checked coefficient by coefficient.
The analytic estimates are proved separately, not inferred from sampling.
"""
import json
from collections import Counter,defaultdict
from itertools import combinations,combinations_with_replacement
from fractions import Fraction as F
from audit_pairs import add_log


def scaled_add(dst, src, factor):
    for k, v in src.items():
        dst[k] += v * factor


def logarithm(x):
    ans=Counter()
    add_log(ans,x,F(1))
    return ans


def e(x,y):
    ans=Counter()
    add_log(ans,x+y,x+y)
    add_log(ans,x,-x)
    add_log(ans,y,-y)
    return ans


def bilinear(a,x,y):
    ans=Counter({1:sum(v*t for v,t in zip(a,x))*sum(v*t for v,t in zip(a,y))})
    for i,v in enumerate(a):
        add_log(ans,2*v,-v*x[i]*y[i])
    for i,j in combinations(range(len(a)),2):
        scaled_add(ans,e(a[i],a[j]),-F(1,4)*(x[i]+x[j])*(y[i]+y[j]))
    return ans


def g(s):
    ans=Counter({1:s})
    add_log(ans,1+s,-(1+s)/2)
    add_log(ans,1-s,(1-s)/2)
    return ans


def A(s):
    ans=Counter({1:s*s})
    add_log(ans,1+s,-(1+s)/2)
    add_log(ans,1-s,-(1-s)/2)
    return ans


def f(s):
    ans=Counter({1:-s*(1-s)})
    add_log(ans,1-s,s-1)
    return ans


def check_Q(a):
    n=len(a)
    assert n in (2,3) and sum(a)==1 and a[-1]>0
    ones=[1]*n
    V=[[1 if i==j else -1 for i in range(n)] for j in range(n)]
    s=[1-2*x for x in a]
    R=bilinear(a,ones,ones)
    for i in range(n):
        assert bilinear(a,V[i],V[i])==A(s[i])
        h=bilinear(a,ones,V[i])
        scaled_add(h,g(s[i]),1)
        assert not any(h.values())
    if n==2:
        add_log(R,F(2),1)
        assert R==Counter({1:1})
    else:
        for z in s: scaled_add(R,g(z),-1)
        assert not any(R.values())
        cross=bilinear(a,V[0],V[2])
        for i,sign in enumerate((1,-1,1)):
            scaled_add(cross,f(s[i]),F(sign,2))
        assert not any(cross.values())


def check_fibers(w,p):
    q=1-p
    u=p*q
    m=len(w)
    B0=((q-p)/2)**2   # uB
    cells=defaultdict(list)
    for n in range(1<<m):
        mass=F(1)
        first=second=F(0)
        val=0
        for j,b in enumerate(w):
            if n>>j&1:
                val+=b
                x,dx=p,1
            else:
                x,dx=q,-1
            mass,first,second=mass*x,first*x+mass*dx,second*x+2*first*dx
        cells[val].append((n,mass,first,second))
    left=Counter()
    right=Counter()
    zero=Counter()
    groups=defaultdict(Counter)
    for cell in cells.values():
        ids,P,dP,ddP=zip(*cell)
        v=sum(P)
        left[1]+=u*u*sum(dP)**2/v
        add_log(left,v,u*u*sum(ddP))
        a=[z/v for z in P]
        x=[n.bit_count()-m*p-(q-p)/2 for n in ids]  # sqrt(u) times x
        Q=bilinear(a,x,x)
        R=bilinear(a,[1]*len(a),[1]*len(a))
        scaled_add(right,Q,v)
        scaled_add(right,R,-v*B0)
        for i,t in enumerate(a):
            add_log(right,2*t,v*u*m*t)
        for i,j in combinations(range(len(a)),2):
            k=ids[i]^ids[j]
            d=k.bit_count()
            pair=e(a[i],a[j])
            scaled_add(right,pair,v*(u*(m-d)+B0*d*(d-2)))
            c=v*(((x[i]+x[j])/2)**2-u*(m-d)-B0*(d-1)**2)
            scaled_add(zero,pair,c)
            key=tuple(sorted((ids[i]&k,ids[j]&k)))
            scaled_add(groups[key],pair,c)
    assert not any(zero.values())
    assert all(not any(s.values()) for s in groups.values()),(w,p)
    assert left==right,(w,p,left,right)
    return len(cells),len(groups),max(map(len,cells.values()))


def run():
    result=Counter()
    for d in range(2,34):
        for n in (2,3):
            for cuts in combinations(range(1,d),n-1):
                piv=(0,)+cuts+(d,)
                a=tuple(F(y-x,d) for x,y in zip(piv,piv[1:]))
                if sorted(a,reverse=True)!=list(a): continue
                check_Q(a)
                result['posteriors_'+str(n)]+=1
    for m in range(1,7):
        for w in combinations_with_replacement((1,2,3,4),m):
            for p in (F(1,2),F(1,3),F(2,5),F(1,16)):
                n,g,r=check_fibers(w,p)
                result['inputs']+=1
                result['outputs']+=n
                result['groups']+=g
                result['max_representations']=max(result['max_representations'],r)
                result['exactly_three']+=int(r==3)
    return dict(result)


if __name__=='__main__':
    if not __debug__: raise SystemExit('run without -O')
    print(json.dumps(run(),indent=2))

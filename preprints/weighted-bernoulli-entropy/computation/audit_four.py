"""Exact checks of the fair-coin and local fourth derivative identities.

The proof for arbitrary m is in the accompanying manuscript. This separate
check enumerates small examples, including signed weights and zero entries.
Logs here are formal rational combinations of logs of primes.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import comb
from pathlib import Path
import json
from audit_pairs import add_log

a,b,delta=Q(306,1000),Q(78,1000),Q(3,1000)


def analytic_checks():
    ll,lu=Q(6931,10000),Q(6932,10000)
    tl,tu=Q(10986,10000),Q(10987,10000)
    for x,lo,hi in [(2,ll,lu),(3,tl,tu)]:
        z=Q(x-1,x+1)
        lower=2*sum(z**(2*i+1)/(2*i+1) for i in range(10))
        assert lo<lower<lower+2*z**21/21/(1-z*z)<hi
    assert 1+tl-3*lu+delta>0 and tl-3*lu/2+delta>0
    assert (1+tl-3*lu+delta)*4*(a-b)/3>(2*b/3)**2
    assert min(3*ll-tu-4*a/3,5*ll/3-tu,ll/2-a)>Q(1,25)
    assert a+b+delta>2*lu-1 and delta*(a-b)>b*b/9
    for m in range(3,12):
        assert (1<<m)-4+max(0,(1<<m)-4-16*m)>=Q(m*(1<<m),8)
    assert 16**24>25*9**24*32**3 and Q(1,8*25)-delta==Q(1,500)
    assert 384<Q(196,10)**2 and 6<Q(245,100)**2
    assert sum(Q(1,f) for f in [1,1,2,6,24])>Q(27,10)
    assert Q(196,27)+4*Q(245,100)+3<21
    assert Q(1,4)-Q(1,160**2)>Q(100,401)
    assert Q(4,500)>21*Q(401,100)**2/(2*160**2)


def info(f,m):
    ones=zeros=(1<<m)-1
    for x in f:
        ones &= x
        zeros &= ~x
    return (ones|zeros,ones.bit_count()-zeros.bit_count(),
            Q(sum(2*x.bit_count()-m for x in f),len(f)))


def case(cells,m,count):
    zero=Counter()
    rhs=Counter()
    lhs=Counter()
    four=defaultdict(list)
    avg={}
    zsum=0
    for y,f in cells.items():
        r=len(f)
        col=tuple(sum(1 if x>>j&1 else -1 for x in f) for j in range(m))
        Z=sum(k!=0 for k in col)
        zsum+=Z*r
        if r%2==0:
            key=tuple(Q(x,r) for x in col)
            assert key not in avg
            avg[key]=y
        t=[2*x.bit_count()-m for x in f]
        M=Q(sum(t),r)
        V=Q(sum(x*x for x in t),r)-M*M
        # Direct expression from path derivatives of output mass, times 2**m.
        lhs[1]+=r*M*M
        add_log(lhs,Q(r,1<<m),sum(x*x-m for x in t))
        u2=u3=v3=0
        for A in combinations(f,2):
            K,U,mean=info(A,m)
            assert U==mean
            u2+=U**2-K.bit_count()
        for A in combinations(f,3):
            K,U,mean=info(A,m)
            u3+=U**2-K.bit_count()
            v3+=U*(mean-U)
        zero.update({'pair':u2,'triple':u3,'cross':v3,'var':r*(M*M+V-m)})
        term=Counter({1:M*M+delta*(M*M+V-m)+Q(4,r)*(a*u3+b*v3)})
        add_log(term,r,M*M+V-m)
        add_log(term,2,-r*M*M-Q(r,2)*V+r*m-sum(Q(r*r-s*s,2*r) for s in col))
        for k,v in term.items(): rhs[k]+=v*r
        if r==4:
            K,C,_=info(f,m)
            key=tuple(sorted(x&~K for x in f))
            four[key].append((term,K,C))
        count['outputs']+=1
        count['size_'+str(r)]+=1
    assert lhs==rhs and not any(zero.values())
    assert 8*zsum>=m*(1<<m) or m<3
    for f,terms in four.items():
        K=terms[0][1]
        n0=K.bit_count()
        assert len(terms)==1<<n0 and all(k==K for _,k,_ in terms)
        assert sum(c for _,_,c in terms)==0
        assert sum(c**2 for _,_,c in terms)==n0*len(terms)
        A=[0]*4
        N=0
        for j in range(m):
            col=[1 if x>>j&1 else -1 for x in f]
            if abs(sum(col))==2:
                s=sum(col)//2
                A[col.index(-s)]+=s
                N+=1
        M0=Q(sum(A),2)
        e=[x-M0/2 for x in A]
        v=[2*x.bit_count()-(m-n0)-M0 for x in f]
        assert sum(v)==0 and sum(e)==0
        rec=Counter({1:(a+b+delta+1)*M0**2-a*N+(1+delta)*n0-delta*m})
        rec[1]+=sum((a-b)*t*t-b*t*z/3+delta*z*z/4 for t,z in zip(e,v))
        rec[2]=Q(N,2)-2*M0**2
        check=Counter()
        for term,_,_ in terms:
            for k,w in term.items():check[k]+=w/len(terms)
        assert rec==check
        count['four_groups']+=1
        count['four_with_common']+=int(n0!=0)


def fourth(cells,m,p):
    q=1-p
    u=p*q
    lhs,rhs=Counter(),Counter()
    moments=Counter()
    for f in cells.values():
        masses=[]
        for x in f:
            # Leibniz multiplication, orders zero through four.
            t=[Q(1),0,0,0,0]
            for i in range(m):
                y,z=(p,1) if (x>>i)&1 else (q,-1)
                t=[v*y+(j*t[j-1]*z if j else 0) for j,v in enumerate(t)]
            masses.append(t)
            for j,v in enumerate(t): moments[j]+=v*v*u**j/t[0]
        P,d,dd,d3,d4=map(sum,zip(*masses))
        # Automatic differentiation of P log P by the product rule.
        logd=[0]
        for i,v in enumerate((d,dd,d3,d4)):
            logd.append((v-sum(comb(i,k)*[P,d,dd,d3][k]*logd[i+1-k]
                                for k in range(1,i+1)))/P)
        add_log(lhs,P,d4)
        lhs[1]+=sum(comb(4,j)*t*logd[4-j] for j,t in enumerate((P,d,dd,d3)))
        for t in masses:add_log(rhs,P/t[0],t[4])
        rhs[1]+=(4*d*d3+3*dd*dd)/P-6*d*d*dd/P**2+2*d**4/P**3
    assert lhs==rhs
    for j,fact in enumerate([1,1,2,6,24]):
        assert moments[j]==fact*fact*comb(m,j)


def run():
    analytic_checks()
    n=Counter()
    for m in range(1,8):
        for w in combinations_with_replacement((-3,-1,0,1,2,4,7),m):
            if not any(w): continue
            cells=defaultdict(list)
            for x in range(1<<m):
                cells[sum(t for j,t in enumerate(w) if x>>j&1)].append(x)
            if max(map(len,cells.values()))>4:continue
            n['inputs']+=1
            case(cells,m,n)
            if m<5 or n['inputs']%11==0:
                fourth(cells,m,Q(2,5))
                n['fourth_derivatives']+=1
    return dict(n)


if __name__=='__main__':
    if not __debug__:raise SystemExit('run without -O')
    print(json.dumps(run(),indent=2))

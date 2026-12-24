"""Checks for theorem Q. The constants use rational interval bounds.
Other finite tests are exact rational checks and 52-digit consistency tests.
"""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from decimal import Decimal,localcontext
import json
if not __debug__:raise RuntimeError('Enable assertions')

def log_bounds(x):
    assert x>=1
    z=(x-1)/(x+1)
    lo=2*sum(z**j/j for j in range(1,64,2))
    return lo,lo+2*z**65/65/(1-z*z)

def constants():
    r=lambda t:2*(t-1)*(2*t-1)/(2*t*t-1)
    a,b=F('3.71581920'),F('3.71581921')
    assert log_bounds(a)[1]<r(a)
    assert log_bounds(b)[0]>r(b)
    B=F('0.733038')
    assert 2*b*log_bounds(b)[1]**2/((a-1)*(2*a-1))<B
    assert 2*a*log_bounds(a)[0]**2/((b-1)*(2*b-1))>F('0.733037')
    c=F('1.109067')
    assert B*c**3<1
    for t in map(F,range(1,7)):
        x=t-1
        assert ((2*t*t-1)**2-t*((8*t-6)*(2*t*t-1)-4*t*(4*t*t-6*t+2))
                ==4*x**4+4*x**3-2*x-1)
    return {'bracket':[str(a),str(b)],'B_upper':str(B),'c':str(c),'margin':str(1-B*c**3)}

def check2():
    count=0
    for theta,x,y in product((F(2,15),F(1,20),F(1,128),F(0)),
                             (F(j,16) for j in range(1,17)),
                             (F(j,24) for j in range(1,241))):
        t=y+1
        lo,hi=log_bounds(t)
        d=max(F(1,2),1-theta*t/y)
        assert d>=F(1,2) and F(1,2)+d*y >= (1-2*theta)*(t-F(1,2))
        h=(t*hi-y)/y
        assert 0<h<=y
        assert F(1,x)-1/(x+y)+2/(x+h)-1/(x+2*d*y)>0
        z=x*y*(x+h)**2/((x+y)*(x/2+d*y))
        assert z<=y*(1+h)**2/(t*(F(1,2)+d*y))
        assert (1-2*theta)*z<=2*t*hi**2/((t-1)*(2*t-1))<F('0.733038')
        count+=1
    return count

def check_model(weights,prob):
    # Compare direct curvature to (1), and check the allocation & row bounds.
    p=Decimal(prob)
    q=1-p
    u=p*q
    m=len(weights)
    z=Decimal(0)
    theta=2*p/q
    space=defaultdict(list)
    for x in product((0,1),repeat=m):
        k=sum(x)
        s=sum(a*b for a,b in zip(x,weights))
        v=(p**k if k else Decimal(1))*(q**(m-k) if k<m else Decimal(1))
        f=k/p-(m-k)/q
        space[s].append((x,v,f,f*f-k/(p*p)-(m-k)/(q*q)))
    def phi(a,b):
        if not a:return b
        return a*(a/b).ln()+b-a
    def near(a,b):assert abs(a-b)<Decimal("1e-39"),(a,b)
    direct=V=signed=rows=spare=z
    bad=changes=total=0
    for states in space.values():
        mu=sum(v for _,v,_,_ in states)
        d=sum(v*f for _,v,f,_ in states)
        dd=sum(v*g for _,v,_,g in states)
        direct+=u*u*(d*d/mu+dd*mu.ln())
        w=[(x,v/mu) for x,v,_,_ in states]
        A=[sum((v for x,v in w if x[i]),z) for i in range(m)]
        b=[1-a for a in A]
        for i in range(m):
            if all(x[i] for x,_ in w):A[i]=Decimal(1);b[i]=z
        V+=mu*sum((a-p)**2 for a in A)
        def flag(i):return 0<b[i]<2*theta
        def alloc(j,i):
            if not b[i] or not b[j] or flag(i)==flag(j):return Decimal('.5')
            if flag(i):return theta/b[j]
            return 1-theta/b[i]
        for j in range(m):
            row=Fv=W=Av=Bv=z
            if flag(j):bad+=1
            for i in range(m):
                if i==j:continue
                c=alloc(j,i)
                near(c+alloc(i,j),1)
                if c!=Decimal('.5'):changes+=1
                total+=1
                def cell(s,t):
                    joint=sum((v for x,v in w if x[i]==s and x[j]==t),z)
                    return phi(joint,(A[i] if s else b[i])*(A[j] if t else b[j]))
                f11,f10,f00=cell(1,1),cell(1,0),cell(0,0)
                signed+=mu*(q*q*f11-2*u*f10+p*p*f00)
                spare+=mu*p*p*f00
                val=f10-q/p*c*f11
                if not flag(j):assert val<Decimal('1e-40')
                row+=val
                if flag(j) and A[i]:
                    ts=sum((v for x,v in w if x[i] and not x[j]),z)/b[j]
                    ratio=ts/A[i]
                    Av+=A[i];Bv+=ts
                    Fv+=phi(ts,A[i])
                    W+=c*A[i]*(ratio-1)**2
                    near(f10,b[j]*phi(ts,A[i]))
                    assert f11+Decimal('1e-40')>=b[j]**2*A[i]*(ratio-1)**2/2
                    if ratio>1:assert c+Decimal('1e-40')>=1-theta*ratio/(ratio-1)
            rows+=mu*row
            if flag(j):
                bound=Decimal('.733038')/(1-2*theta)*Av+2*abs(Bv-Av)
                assert Fv**2<=W*bound+Decimal('1e-40')
                assert row<=p/(2*q)*bound+Decimal('1e-40')
    near(direct,V+signed)
    near(direct,V-2*u*rows+spare)
    return bad,changes,total

def main():
    tests=[]
    with localcontext() as ctx:
        ctx.prec=52
        for w in ([1,2,3],[1,1,2,4],[1,1,3,4,5],[0,2,-2,1,3],
                  [1,2,4,7,8,9],[1,2,3,4,5,7,9],[1,2,-1,2,1,4,7],
                  [1,2,4,8,16,32,64,127],[1,2,2,-2,4,5,9,10]):
            for p in ('0.0625','0.04','0.01','0.003'):
                tests.append(check_model(w,p))
    b,c,t=map(sum,zip(*tests))
    assert b and c
    return dict(rational_bounds=constants(),two_point_tests=check2(),decimal_precision=52,
                models=len(tests),active_rows=b,changed_shares=c,total_shares=t)
if __name__=='__main__':print(json.dumps(main(),indent=2))

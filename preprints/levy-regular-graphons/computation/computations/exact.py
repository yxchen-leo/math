"""Finite identity tests for the entropy argument. Standard Python, exact arithmetic."""
from fractions import Fraction as F
from itertools import product
from math import floor
import random

def mv(W,z):
    return [sum(x*y for x,y in zip(row,z)) for row in W]

def dot(x,y):
    return sum(i*j for i,j in zip(x,y))

def require(x):
    if not x:
        raise AssertionError("exact comparison failed")

def test(W,q,r):
    require(sum(q)==1 and dot(q,r)==0)
    n=len(q)
    K=[[w*(1-w) for w in row] for row in W]
    l=min(map(min,K)); u=max(map(max,K))
    t=(u-l)/(u+l)
    B=1+t*t/(4*(1-t))
    v=mv(K,q)
    dq=[a*b for a,b in zip(q,r)]
    dv=mv(K,dq)
    j=sum(q[i]*r[i]*(v[i]*r[i]+dv[i]) for i in range(n))
    jac=sum(q[i]*q[b]*K[i][b]*(r[i]+r[b])**2/2 for i in range(n) for b in range(n))
    require(j==jac)
    a=sum(q[i]*v[i]*(r[i]+dv[i]/(2*v[i]))**2 for i in range(n))
    d=sum(q[i]*dv[i]**2/v[i] for i in range(n))
    require(a==j+d/4 and a<=B*j)
    require(j>=l*dot(q,[z*z for z in r]))
    return a==B*j

def check_operators():
    rng=random.Random(260808169)
    count=0
    for n in range(2,9):
        for _ in range(24):
            q=[rng.randint(1,61) for i in range(n)]
            q=[F(x,sum(q)) for x in q]
            z=[F(rng.randint(-7,7),rng.randint(1,6)) for i in range(n)]
            r=[x-dot(z,q) for x in z]
            W=[[F(0)]*n for i in range(n)]
            for i in range(n):
                for b in range(i+1):
                    W[b][i]=W[i][b]=F(rng.randint(1,38),39)
            test(W,q,r)
            count+=1
    for p in [F(1,100),F(1,20),F(1,16),F(2,5)]:
        require(test([[p,F(1,2)],[F(1,2),p]],[F(1,2)]*2,[1,-1]))
    return count

def rounding():
    n=0
    for v in product(range(4),repeat=4):
        a=sum(v)
        if not a:continue
        for k in (2,6,18,40):
            total=[0]*len(v)
            for j in range(a):
                x=0;b=0
                for i,m in enumerate(v):
                    x+=m
                    t=(k*x+j)//a
                    require(abs(t-F(k*x,a))<1 and t>=b)
                    total[i]+=t-b
                    b=t
                require(b==k)
            require(total==[k*z for z in v])
            n+=1
    return n

def square_b(p):
    l=p*(1-p);u=F(1,4)
    t=(u-l)/(u+l)
    return (1-2*p)**2*(1+t*t/(4*(1-t)))

def null_example():
    x=[F(0),F(1,2),F(1)]
    W=[[F(1,2)+(i-F(1,2))*(j-F(1,2)) for j in x] for i in x]
    K=[[z*(1-z) for z in row] for row in W]
    r=[1,-2,1]
    require(mv(W,[F(1,3)]*3)==[F(1,2)]*3)
    require(mv(W,r)==[0]*3 and mv(K,r)==[-F(1,8),0,-F(1,8)])

if __name__=='__main__':
    print('symmetric matrices',check_operators(),'sharp vector examples',4)
    print('rounding examples',rounding())
    require(square_b(F(1,16))<1<square_b(F(1,100)))
    print('R^2 B at p=1/16', square_b(F(1,16)))
    print('R^2 B at p=1/100', square_b(F(1,100)))
    require(square_b(F(58506,10**6))>1>square_b(F(58507,10**6)))
    print('floor criterion threshold in (0.058506,0.058507)')
    null_example()
    print('nullspace example checked')

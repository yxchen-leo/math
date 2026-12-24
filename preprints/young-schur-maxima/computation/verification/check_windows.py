"""Finite rational identities used for the window energy and integer repair.

This does not use a floating point approximation to the limiting profile.
The cell means are arbitrary monotone rational slopes, testing the exact
discrete identities before the comparison with the arcsine density.
"""
from fractions import Fraction as Q
from itertools import product
from collections import Counter

def pos(x):
    return max(x,0)

def check_words(m):
    # Scale the slopes by m to use integers in the correlation identities.
    w=[2*j+1-m for j in range(m)]
    count=0
    for v in product((-1,1),repeat=m):
        if sum(v):
            continue
        count+=1
        r=[m*x-y for x,y in zip(v,w)]
        s=[-1]*(m+2)+list(v)+[1]*(m+2)
        a=[0]
        for x in r:
            a.append(a[-1]+x)
        assert a[-1]==0
        a=[0]*(m+3)+a+[0]*(m+3)
        def D(k):
            return sum((x-y)**2 for x,y in zip(a,a[k:]))
        assert D(0)==0 and D(1)==sum(x*x for x in r)
        hooks=Counter(j-i for i in range(m) for j in range(i+1,m)
                      if v[i]==1 and v[j]==-1)
        for k in range(1,m+2):
            C=sum(x*y for x,y in zip(r,r[k:]))
            assert D(k+1)-2*D(k)+D(k-1)==2*C
            assert sum((x-y)**2 for x,y in zip(s,s[k:]))==8*hooks[k]+4*k
            assert abs(4*m*m*hooks[k]+C-D(1))<=8*m*m*k
        # An adjacent swap or a longer swap changes the area by its displacement.
        inv=sum(hooks.values())
        for i in range(m):
            for j in range(i+1,m):
                if v[i]==v[j]:
                    continue
                z=list(v)
                z[i],z[j]=z[j],z[i]
                area=sum(1 for u in range(m) for t in range(u+1,m)
                         if z[u]==1 and z[t]==-1)
                assert area==inv+(j-i)*v[j]
    return count

def rounding():
    checks=0
    for d in range(1,26):
        for u in range(d):
            x=Q(u,d)
            for j in range(-15,16):
                h=j-x
                residual=h*h-x*(1-x)-(1-2*x)*h
                assert residual==j*(j-1)
                assert residual>=pos(abs(h)-1)**2
                checks+=1
    return checks

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print('PASS balanced step words',sum(check_words(m) for m in range(2,15,2)))
    print('PASS rounding inequalities',rounding())

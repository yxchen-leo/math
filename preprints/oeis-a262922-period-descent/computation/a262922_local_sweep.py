"""Local tests with center K congruent to A/B at 2 and 0 at odd primes.
A state (a,y,d) means X=(K*a+y)/d and lambda=a/d. 
The gcd at offset i is virtual at odd places. At 2 use B*X, B*(K+i).
Records are exact until a test fails or 2-part of d is too big.
"""
from math import gcd
def low(n):return abs(n)&-abs(n)
def odd(n):return n//low(n) if n else 0
def horizon(i,A,B):return abs(odd(i))*low(B*i+A)
def transition(R,A,B,i,a,y,d):
    # if y=a*i then the incoming value is proportional
    if y==i*a:
        return 0,a,1,0
    n=A*a+B*y
    e=low(d)
    assert n%e==0
    # gcd at 2 and at odd primes respectively
    m=gcd(n//e,low(B*i+A))
    l=gcd(odd(y),odd(i)*odd(d))//odd(d)
    assert y%odd(d)==0 and l>=1 and m>=1,(R,A,B,i,a,y,d)
    g=l*m
    if g==1:return a+d,y+(R+i)*d,d,1
    h=gcd(a,g)
    assert y%h==0
    return a//h,y//h,d*(g//h),g
def escape(R,A,B,i,c,*,top=400,trap=None,trace=False):
    start=i; a,y,d=0,c,1; last=i; v=0
    for i in range(start+1,top+1):
        if i>0 and low(d)> (trap or 8*(A+B)*(i+1)):
            return i,last,v
        a,y,d,g=transition(R,A,B,i,a,y,d)
        if trace:print(i,g,a,y,d,low(d))
        if g==0:last=i;v+=1
    return None,last,v
def test(R,A,B,H=120,top=400,L=0,trap=None,prune=False):
    from time import time
    t=time()
    blocked=[]; cost=0; latest=0; last=-H; n=0
    for i in range(-H,L+1):
        if not i:continue
        D=horizon(i,A,B)
        assert D>0
        for c in range(1,6*D+1):
            if prune and i+1<=L and 0:continue
            n+=1
            e,j,v=escape(R,A,B,i,c,top=top,trap=trap)
            cost+=(e or top)-i
            latest=max(latest,e or top)
            if j>last:last=j
            if e is None:blocked.append((i,c,j,v))
    print(R,A,B,H,L,'n',n,'steps',cost,'stuck',len(blocked),blocked[:3],'last',last,'depth',latest,round(time()-t,3),flush=True)
    return blocked
if __name__=='__main__':
    for R in range(4,9):test(R,1,3,H=34,L=40)

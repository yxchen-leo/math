"""Arithmetic checks for the phase restrictions and two-target constructions."""
from math import gcd
from verify_lift import sig, exponent


def F(p,y):
    return p*y-sig(y-1)+2


def s_track(n,x,end):
    y=x
    events = {}
    for j in range(n+1,end+1):
        d = j+1-2*y
        if d>0:
            events[j-n] = d
        y=2*y-j*(d<=0)
    return events


def power(alpha,t,d):
    b,c=alpha
    return (64*d)**c >= t**b and d**c <= t**b


def table(a,alpha,beta=None,selector=0):
    N=1 << a
    p,b=alpha
    if beta is None:
        d=p*a//b
        u=1
    else:
        r,h=beta
        assert r*b < p*h and p*h+r*b < b*h
        g=b*h//gcd(b,h)
        i=g*p//b
        j=g*r//h
        # 2**d >= 2**((alpha-beta)*a) * a**2 * (1-alpha)*(2-alpha)
        numerator=(a*a*(b-p)*(2*b-p))**g << ((i-j)*a)
        denominator=(b*b)**g
        d=a%2+1
        while (denominator << (d*g))<numerator:
            d+=2
        assert (denominator << ((d-2)*g)) < numerator
        lo,hi=1,1 << a
        while lo<hi:
            mid=(lo+hi)//2
            if (mid << (2+d))**b >= (N**p):
                hi=mid
            else:
                lo=mid+1
        u=(lo|1)+2*selector
        assert (u << (1+d))**b <= N**p
    v=u<<d
    x=N//4+1-v//4
    assert d>=2 and x>=1
    R=s_track(N,x,N+2*a)
    assert R[2]==v-1 and min(R.values())>1 and power(alpha,N+2,R[2])
    s=F(a+2,v)
    d1=exponent(s)
    w=s>>d1
    t=2+2*a-d1
    z=F(t,w)
    assert R[t]==z-1 and F(2*a+2,s)==(z << d1)
    if beta is not None:
        assert d1==d and power(beta,N+t,z-1)
    else:
        assert z-1<=1+(2*a+2)*(a+4)
        if (a+4-d)&(a+3-d)==0:
            assert z==t+2
    return x,t,z-1


def pairs():
    n1=n2=0
    for a in range(5,14):
        N=1<<a
        for x in range(1,N+1):
            R=s_track(N,x,N+4*a)
            for t,d in R.items():
                if d<1:continue
                v0=d+1
                v=v0
                for k in range(4):
                    if (2*(t+(k+1)*a)+1)*v>=N:break
                    for j in range(1,a+1):
                        t1=t+k*a+j
                        if t1 not in R:continue
                        z=R[t1]+1
                        assert R[t1] >= t1+1
                        if (v << j) % N==0 and ((v << j)//N)%2:
                            assert k%2==1
                            assert F(t+(k+1)*a,v)==(z << (a-j))
                            n2+=1
                        else:
                            assert N<=((v << j)+z)
                            assert (1<<j)*N<=z*N+2*t1*v*(1<<j)
                            n1+=1
                    s=F(t+(k+1)*a,v)
                    if a%2==0 and (t-exponent(v))%2:assert exponent(s)==exponent(v)
                    v=s
    return n1,n2


def fields():
    total=0
    for a in (20,21,32,33,64):
        for t in range(0,80):
            for y in range(1,400):
                d=(7*y+3*t)%a
                Z=(y-1)% (1<<d)
                B=(y-1)>>d
                p=t+a
                assert F(p,y)==F(p,Z+1)+(((p-d)*B-sig(B))<<d)
                total+=1
    return total


if __name__=="__main__":
    print("non-aligned / aligned", pairs(), "fields",fields())
    count=0
    for a in [192,199,240,256,384,401,600,768,1024]:
        for alpha,beta in [((1,2),(1,3)),((2,5),(1,5)),((5,8),(1,4)),((2,3),(1,6))]:
            for s in range(4):
                table(a,alpha,beta,s)
                count+=1
            table(a,alpha)
            count+=1
    print("constructed",count)
    print("a=240, 1/2 -> 1/3",table(240,(1,2),(1,3)))
    for j in range(6,10):
        a=2*((1<<j)-4)
        print("a",a,"1/2 -> log",table(a,(1,2))[1:])

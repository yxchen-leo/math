"""Small integer and complex-arithmetic checks of the four-block argument.
The asymptotic estimates are proved in the note, not tested by a finite cutoff.
"""
from cmath import exp,pi
from math import cos
from random import Random

def sigma(n):
    return sum(i*(1<<i) for i in range(n.bit_length()) if n&(1<<i))

def T(l,b):
    return l*b-sigma(b)

def e(n,q):
    return exp((2j*pi/q)*(n%q))


def facts(a,b,h,z,j):
    n=1<<a
    v=1<<b
    u=n//v
    r=a-b
    assert u%v==0
    left=0j
    right=0j
    ph=[e(i**2+3*i,n) for i in range(n)]
    for P in range(1,u,2):
        p=((sigma(P)+z-1)*pow(P,-1,u)-h)%u
        c=(((sigma(P)+z-1-(n+p+h)*P)//u)*pow(P,-1,v))%v
        w=[0j]*v
        for Z in range(v):
            d=P+u*Z
            t=(c+pow(P,-1,v)*(sigma(Z)-(p+h-r)*Z))%v
            m=n+p+u*t
            assert (m+h)*d-sigma(d)+1-z==((m+h)*d-sigma(d)+1-z)//n*n
            assert m==n+((sigma(d)+z-1)*pow(d,-1,n)-h)%n
            left+=e(-j*d,n)*ph[m-n]
            w[t]+=e(-j*Z,v)
        g=ph[p::u]
        fw=[sum(w[t]*e(-s*t,v) for t in range(v))/v for s in range(v)]
        fg=[sum(g[t]*e(-s*t,v) for t in range(v))/v for s in range(v)]
        right+=v*e(-j*P,n)*sum(fg[s]*fw[-s] for s in range(v))
        for s in range(v):
            y=s*pow(P,-1,v)%v
            prod=1.
            for i in range(1,b+1):
                qr=1<<i
                prod*=abs(cos(pi*(((p+h-r-b+i)*y-j)%qr)/qr))
            assert abs(prod-abs(fw[s]))<2e-9
        corr=sum(abs(sum(g[(t+d)%v]*g[t].conjugate() for t in range(v)))**2
                 for d in range(v))
        assert abs(sum(abs(f)**4 for f in fg)-corr/v**3)<2e-9
    assert abs(left-right)<n*1e-9
    return n//2


def four_point(b,j):
    v=1<<b
    avg=0
    first=0
    for lam in range(v):
        for y in range(v):
            prod=1.
            for i in range(1,b+1):
                qr=1<<i
                prod*=abs(cos(pi*(((lam-b+i)*y-j)%qr)/qr))
            avg+=prod**2/v
            first+=prod/v
    assert avg<=1+b/2+5e-9
    if j%v==0:
        assert abs(avg-(1+b/2))<5e-9
    return round(first,4),round(avg,5)


def trajectories(a):
    n=1<<a
    cases=0
    for m in range(n,n+n//4):
        for seed in (1,2,7,n//2+1,n):
            for sign in (1,-1):
                if sign<0 and seed==1:
                    continue
                y=seed if sign==1 else m+2-seed
                B=0
                for l in range(4*a+2):
                    x=y if sign==1 else m+l+2-y
                    assert (seed<<l)==m*B+T(l,B)+x
                    h=l+1
                    displacement=m+h+1-2*y
                    A=2*B+1
                    z=sign*displacement
                    assert (seed<<h)==(m+h)*A-sigma(A)+1-z
                    if h>=a:
                        p,d=divmod(A,n)
                        assert (m+h)*d-sigma(d)+1-z==((m+h)*d-sigma(d)+1-z)//n*n
                        assert (seed<<h)==n*(m*p+T(h-a,p))+(m+h)*d-sigma(d)+1-z
                    digit=int(2*y>m+h)
                    B=2*B+(digit if sign==1 else 1-digit)
                    y=2*y-(m+h)*digit
                    cases+=1
    return cases


def chunks():
    rng=Random(7756)
    for _ in range(5000):
        l=rng.randint(12,72)
        a,b,c=sorted(rng.sample(range(1,l),3))
        B=rng.randrange(1<<l)
        q=B>>c<<c
        H=B>>b<<b
        R=(B-H)>>a<<a
        assert T(l,B)==T(l,q)+T(l,H-q)+T(l,R)+T(l,B-H-R)
        assert T(l,H)-T(l,q)<=l*(1<<c)


if __name__=="__main__":
    chunks()
    print("odd words",sum(facts(a,a//2,3*a+1,z,j)
                      for a in range(3,13) for z,j in ((1,1),(-1,2),(8,5))))
    for b in range(1,9):
        print("frequency norms",b,*four_point(b,5),"at zero",*four_point(b,0))
    print("orbit endpoint equations",sum(trajectories(a) for a in (5,8,10)))

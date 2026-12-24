"""Rigorous enclosures for MO 507347. Requires python-flint 0.9.0.
Use a regular Python interpreter. No input data or network calls are needed.
All checks use strict comparisons of Arb enclosures or exact integers.
The sole floating point root guesses are verified by Sturm counts.
"""
import sys
import math
from flint import arb, ctx
if not __debug__:
    raise RuntimeError("Run without -O")
ctx.prec = 472
R = arb
pi = R.pi()
fac = R.fac_ui
zero = R(0)
one = R(1)

def high_count_guess(x,n,j):
    # Twice the Laguerre Jacobi matrix, diagonal 4i+j, j=1 or 3
    v,t = 1.,0
    for i in range(n):
        v = 2*x-4*i-j - 2*i*(2*i+j-2)/(v or 1.e-75)
        if v<0:
            t+=1
    return t

def sturm(x,n,j):
    # Leading monic determinants at 2x. No zero pivot is admitted.
    u,v,t = zero,one,0
    for i in range(n):
        u,v=v,(2*x-4*i-j)*v-2*i*(2*i+j-2)*u
        assert v>0 or v<0
        if (u<0)!=(v<0):
            t+=1
    if n<=79 or n%11==0:
        with ctx.workprec(4*n+500):
            ref = x.laguerre_l(n,R(j-2)/2)*fac(n)*((-1)**n)
        assert (v/(1<<n)-ref).contains(0) and abs((v/(1<<n)-ref)/ref)<R("0.001"),(n,j,str(ref)[:90],str(v/(1<<n))[:90])
    return t,v/(1<<n)

def isolate(n,j,rank):
    # Rank 1 = largest. Guess the bracket, then verify independently.
    l,h=0.,4.*n+8.
    for _ in range(58):
        m=(l+h)/2
        if high_count_guess(m,n,j)>=rank:
            l=m
        else:
            h=m
    z=round(l*(1<<36))
    u,v=R(z-2)/(1<<36),R(z+2)/(1<<36)
    assert u>0 and sturm(u,n,j)[0]==rank and sturm(v,n,j)[0]==rank-1
    return u.union(v)

def main_roots(k):
    a,b,d=isolate(k,1,2),isolate(k,1,1),isolate(k-1,3,1)
    assert a<d and d<b
    l=d.lower()
    p=abs(sturm(l,k,1)[1])
    assert a<l and l>1
    e=k*(d.upper()-l)**2/(2*l)
    assert e<R("0.01")
    A=p.root(k).union((p/(1-e)).root(k))
    return a,b,d,A


def initial(k,A):
    """Lower bound 1-eps for f(L) on 0..1; no reliance on the asker's proof."""
    # For the odd tail take even M; for M=2 discard the positive m=2.
    M=32 if k<=10 else (8 if k<=25 else 2)
    q=fac(2*k)/4**k
    assert A<(M+1)*k
    geom=A**(k*(M-1))*q/fac(k*(M+1))/M/(1-(A/((M+1)*k))**k)
    scale=2*k*(-k+R(1)/2).exp()/(pi*k).sqrt()
    # sum (m-1)^(-1) m^(-1/2) over odd m>M
    err=2*k*geom+scale*(1/R(M-2).sqrt() if M>=4 else 3/R(8).sqrt())
    if M==2:
        return err
    f=math.factorial
    # Polynomial 2^k He_{2k}(G) in G^2 and the exact Gaussian moments.
    Q=[(-1)**(k-j)*f(2*k)*2**j//(f(k-j)*f(2*j)) for j in range(k+1)]
    g=[1]
    for j in range(1,k*M+1):
        g.append(g[-1]*(2*j-1))
    power=[1]
    partial,low=zero,zero
    for m in range(1,M+1):
        nxt=[0]*(m*k+1)
        for j,x in enumerate(power):
            for i,y in enumerate(Q):
                nxt[i+j]+=x*y
        power=nxt
        if m==1:
            continue
        z=sum(x*y for x,y in zip(power,g))
        partial+=R(2*k*(-1)**m*z)/((m-1)*4**(k*m)*f(k*m))
        low=low.min(partial)
    # Abel summation, including the negative tail estimate at the next degree.
    return -(low.min(partial-err))

def check_budget(k,eps,T,S,G,E,lost):
    assert 1<=T and T<=S and G(S)>0
    # E contains the ordinary errors. lost*G bounds the compact Taylor errors.
    j=E(T)/G(T)
    assert j+lost<1, ('comparison at T',k,j,lost)
    eta=eps*S**k+2*k*k*T.log()*(E(one)*S**k).max(E(T)*(S/T)**k)
    gain=2*k*G(S)*(1-j-lost)
    assert eta<1 and eta<gain, ('budget',k,eta,gain)
    return j+lost,eta,eta/gain

def medium(k):
    a,b,d,A=main_roots(k)
    assert k>=80 and d-a>1 and a>2*k
    B=A*(1-k/(2*(d-1))).root(k)
    K=(4*k+1)/(4*k+1-d)
    T=(d-3*R(k).log()/2)/B
    S=(d+(4*R(k).sqrt()).log())/B
    c=R(2*k)
    def H(h):
        return A*((h-d+K.log())/(2*k)).exp()
    def G(s):
        return (s*B-d).exp()/k/(pi*d).sqrt()
    # Crude compact estimate, needed only for s>=L.
    L=R("2.4")*k/H(c)
    assert H(a)<B and R("1.14")*k<B and B*T>k
    lc=2*(c/pi).sqrt()*(L*H(zero)).max(L*H(c)-c).exp()/G(L)
    x=[c+(a-c)*i/40 for i in range(41)]
    def E(s):
        z=[(s*H(y)-y).exp() for y in x]
        mid=sum((h-l)*v.max(w)/(pi*l).sqrt()/2
                for l,h,v,w in zip(x,x[1:],z,z[1:]))
        vert=(1+R(k).log())/(pi*c).sqrt()*(R("1.14")*k*s-c).exp()
        return mid+vert+2*(-c).exp()+(s**k)*R(-k).exp()
    return check_budget(k,initial(k,A),T,S,G,E,lc)


def vertical(k,c,roots,T,count):
    """Return an upper bound on every slope, and bounds for the ray integrals at 1,T."""
    angles=[pi*j/k for j in range(1,(k+1)//2,2)]
    assert angles
    offsets=[c-r for r in roots]
    same=[c is r for r in roots]
    assert all(same[i] or abs(x)>0 for i,x in enumerate(offsets))
    def data(y):
        q=one
        alpha,beta=zero,zero
        for z,eq in zip(offsets,same):
            if eq:
                q*=y*y
                alpha+=pi/2
            else:
                q*=z*z+y*y
                angle=arb.atan2(y,z)
                if z>0:
                    alpha+=angle
                else:
                    beta+=angle
        return (zero if q==0 else q.root(2*k)),alpha/k,beta/k
    def ray_upper(vl,vr,alo,ahi):
        # Modulus increases in y. Positive-offset angles increase, negative decrease.
        return (vl.union(vr)*(alo.union(ahi)+angles[0]).cos()).upper()
    Y=R(k*k)
    beta=(c-k+R("0.5")+k*k/(4*Y))*angles[0].cos()-Y*angles[0].sin()
    assert beta<0 and c>k
    w=sum(one/th.sin() for th in angles)/c.sqrt()
    e1,et,peak=w*beta.exp(),w*(T*beta).exp(),beta.upper()
    y=zero
    vm,pa,ma=data(y)
    for i in range(1,count+1):
        z=Y*i*i/(count*count)
        vn,pb,mb=data(z)
        weight=(z-y)/(c*c+y*y).root(4)
        ph=(pa+mb).union(pb+ma)
        mag=vm.union(vn)
        if k>=19:
            # Angles lie in [0, 3pi/2]; beyond pi/2 the cosine is nonpositive.
            assert ph>0 and ph<pi
            h=ray_upper(vm,vn,pa+mb,pb+ma).max(zero)
            e1+=len(angles)*weight*h.exp()
            et+=len(angles)*weight*(T*h).exp()
            peak=peak.max(h)
        else:
            for angle in angles:
                h=(mag*(ph+angle).cos()).upper()
                e1+=weight*h.exp()
                et+=weight*(T*h).exp()
                peak=peak.max(h)
        y,vm,pa,ma=z,vn,pb,mb
    coef=2*(-c).exp()/k/pi.sqrt()
    return peak,coef*e1,coef*et

def cells(a,b,n):
    l=a
    for i in range(1,n+1):
        u=a+(b-a)*i/n if i!=n else b
        assert u>l
        yield l,u
        l=u

def mass(a,b):
    return a.sqrt().erfc()-b.sqrt().erfc()

def vertical_constants():
    # The estimates used for the line Re(z)=2k, k>=80.
    r=R("0.84")
    assert ((320*pi).log()/2+1/R(1920)-(1-r*r).log()/2)/160<R("0.026")
    for l,h,r in [(0,30,84),(30,50,79),(50,70,72),(70,100,65),(100,125,57)]:
        t=R(r)/100
        for y in (l,h):
            x=(R(y)/100)**2
            u=(R("-.974")+(t*(4+x).sqrt()-2*t*t)/(1-t*t)).exp()/t
            assert u*u-x*(1+R("0.49")/(R("0.917")+x))**2 < R("1.13")**2

def small(k):
    assert 3<=k<80
    roots=[isolate(k,1,i) for i in range(k,0,-1)]
    ex=[isolate(k-1,3,i) for i in range(k-1,0,-1)]
    assert all(x<e and e<y for x,e,y in zip(roots,ex,roots[1:]))
    a,b=roots[-2:]
    d=ex[-1]
    c=d if k<=8 else (a if k<=18 else R(2*k))
    T=R([0,0,0,100,116,125,132,139,148][k] if k<=8 else
        (145 if k<=18 else 158))/100
    # The comparison 1 <= T is exact for k=3.
    def U(h):
        if any(h is r for r in roots):
            return zero
        product=one
        for r in roots:
            product*=abs(h-r)
        assert product>0
        return product.root(k)
    A=U(d)
    def umax(i,l,h):
        # [l,h] lies between consecutive roots with right endpoint roots[i],
        # or in [0,roots[0]] when i=0.
        if i==0:
            return U(l)
        e=ex[i-1]
        if h<e:
            return U(h)
        if l>e:
            return U(l)
        return U(e)
    # A supporting exponential for the positive part, via Jensen's inequality.
    wt,num=zero,zero
    for l,h in cells(c if k<=8 else a,b,192):
        v=U(l).min(U(h))
        z=mass(l,h)*(T*v).exp()/k
        wt+=z
        num+=z*v
    lam=num/wt
    assert lam>0
    def G(s):
        return wt*((s-T)*lam).exp()
    peak,u1,uT=vertical(k,c,roots,T,630 if k<=18 else 414)
    assert peak<lam, ('vertical slope',k,peak,lam)
    constant=mass(c,b)*(one if k==3 else 2)+b.sqrt().erfc()*(one if k==3 else 2)
    linear=zero
    if k>8:
        # -P'(c) c rho(c) / (k k!)
        dp=R(k)
        for z in ex:
            dp*=c-z
        linear=(-dp).max(zero)*(c/pi).sqrt()*(-c).exp()/k/fac(k)
        assert lam*T>k
    cos1=(pi/k).cos()
    mid1,midT=zero,zero
    if k>=19:
        assert c<a
        for i in range(k-2,-1,-1):
            lo=roots[i-1] if i else zero
            if roots[i]<c:
                break
            assert roots[i]>c
            m=k-i
            assert 2*m<k
            for l,h in cells(lo.max(c),roots[i],128 if m<=3 else 53):
                z=umax(i,l,h)*cos1
                assert z<lam
                w=mass(l,h)*m/k
                mid1+=w*z.exp()
                midT+=w*(z*T).exp()
    e1=u1+constant+linear+mid1
    et=uT+constant+linear*T**k+midT
    # Compact positive-P intervals. The Taylor remainder is nonnegative below tau.
    tau=(fac(3*k)/fac(2*k)).root(k)
    amp=sum((tau*(pi*j/k).cos()).exp() for j in range(1,2*k,2))/k
    lost=zero
    for i in range(k-2,-1,-2):
        lo=roots[i-1] if i else zero
        if lo>c:
            continue
        assert lo<c
        end=c if c is roots[i] else c.min(roots[i])
        for l,h in cells(lo,end,112 if k<=18 else 24):
            z=umax(i,l,h)
            assert z>0 and z*cos1<lam
            lost+=mass(l,h)*amp/G(tau/z)
    eps=initial(k,A)
    j=et/wt
    assert j+lost<1, ('coefficient',k,j,lost,uT/wt,midT/wt,linear*T**k/wt)
    cost=eps+2*k*k*T.log()*e1.max(et/T**k)
    assert cost*T**k<R('0.85'),('initial budget',k,cost*T**k,eps,T)
    S=(R('0.85')/cost).root(k) if cost>0 else R(4)
    def E(s):
        return e1 if s is one else et
    return check_budget(k,eps,T,S,G,E,lost)

def verify(lo,hi,bounds):
    from time import monotonic
    start=monotonic()
    for k in range(lo,hi+1):
        checks=small(k) if k<80 else medium(k)
        assert all(t<R(b) for t,b in zip(checks,bounds)),(k,checks)
    print("PASS",lo,hi,"strict upper bounds",*bounds,
          "seconds",round(monotonic()-start,2),flush=True)

if __name__=='__main__':
    vertical_constants()
    verify(3,79,("0.70","0.86","0.01"))
    verify(80,1023,("0.16","0.009","0.005"))

"""Explore constants before using integer verification."""
from explore import *
from digits import central_distribution,atoms
DP=np.array(central_distribution(N,1935,10**25)[0],dtype=float)*1e-25
p0=DP[0]
DP/=p0
Z=np.arange(-135,136)
at=np.array(list(atoms().values()),dtype=float)
at/=at.sum(axis=1)[:,None]
lam=-np.log1p(-ps).sum(axis=1)
dp=DP[np.abs(v[:,None]+Z)]
base=DP[np.abs(v)]
e2=Z**2
weights=e*p0*g/d

def linear_bounds(meanpos, second, rel=False):
    # convex/concave quadratics with a bounded second moment
    oper=dp-(DP[abs(Z)][None,:] if rel else 0)
    mid=oper[:,135]
    slope=(oper[:,136]-oper[:,134])/2
    h=oper-mid[:,None]-slope[:,None]*Z
    b=h/np.maximum(1,Z**2)
    upper=mid+np.maximum(slope,0)*meanpos+second*b.max(axis=1)
    lower=mid+np.minimum(slope,0)*meanpos+second*b.min(axis=1)
    if not rel:
        upper=np.minimum(upper,dp.max(axis=1))
        lower=np.maximum(lower,dp.min(axis=1))
    return upper,lower

def improve(dif,mean=6,frac=1):
    # upper g(dif+Z)-frac*g(Z) for dif <0
    slopes=np.linspace(0,1.08*abs(dif)/var,301)
    res=DP[abs(Z+dif)][None,:]-frac*DP[abs(Z)][None,:]-slopes[:,None]*Z
    res=np.maximum.accumulate(res[:,::-1],axis=1)[:,::-1]
    S=slopes*mean+(res@at.T).max(axis=1)
    return S.min(),slopes[S.argmin()]

def eventbound(a=.0001):
    # concentration by unconditional tails
    q=freeZ
    vals=Z.astype(float)
    def bound(fac,alpha):
        f=vals**fac
        return min(t+(np.maximum(f-t,0)@q)/(a*alpha/(e*p0)) for t in f)
    return bound(1,1),bound(2,1),bound(1,.3749),bound(2,.3749)

from digits import free,divisible
freeZ=np.array(free(30),dtype=float)*1e-30

def suffix2(n):
    a=b=0
    while n%2==0:a+=1;n//=2
    while n%5==0:b+=1;n//=5
    x=divisible(a,b)
    return sum((i-67.5)**2*w for i,w in enumerate(x))/sum(x)
sdef2=np.array(list(map(suffix2,d)))

def secmom(UL,lo,hi):
    y=np.minimum(1,UL*hi)
    out=y*sdef2
    u=np.zeros_like(y)
    for j in range(15):
        a=np.minimum(np.floor(10*y),9)
        y=10*y-a
        for dig in range(9):
            z=u+4.5-dig
            out+=np.where(dig<a,z*z+2*z*sdef+8.25*(14-j),0)*10**(-j-1)
        u+=4.5-a
    out+=(u*u+2*u*sdef)*y*1e-15
    return weights@out/lo

def rate(a,b,c):
    M,E2,m,s=eventbound(c)
    A,l=linear_bounds(M,E2)
    A1,l1=linear_bounds(m,s)
    top=np.choose(cl,[A,b*A1,a*A1])*d/e+34000*2.2e-12/c
    bot=np.choose(cl,[l,.5*l1,.374*l1])*d/e-34000*2.2e-12/c
    return top,bot

def overlap(alpha):
    # alpha=h/scale
    ret=[]
    for i in (9,3):
        t=g==i
        P=ps[t,:][:,g<i]
        ret.append(float(weights[t]@((P*np.minimum(alpha[t,None],alpha[g<i])).sum(axis=1))))
    return ret

def crude(minA=.0001,pr=False):
    a,b=1,1
    top,bot=rate(a,b,minA)
    lim=top*np.exp(lam)
    for i in range(19):
        lim=np.minimum(lim,top+(ps*np.minimum(lim[:,None],lim[None,:])).sum(axis=1))
        if i in [1,3,6,9,13,18]:
            r,s=overlap(lim)
            a,b=min(1,3/8*(1+r+s)+.0001),min(1,.625+.75*r+.0001)
            top,bot=rate(a,b,minA)
            if pr:print("crude",i,r,s,a,b,lim.max(),lim[cl>0].max(),weights@lim)
    return lim,a,b

def dual(UL,LL,low,high,us=range(7)):
    # bound W0 Z by conditional disjoint maximum times leading mass.
    # h*D(h) with step bounds on h.  h in [lA,uA] and total mu*h=A/(e*p0)
    hsupV=hsup(UL*high,np.maximum(LL*low,0))
    dup={}
    for u in us:
        arr=hsupV/low+np.where(sdef>u,UL,LL)*(sdef-u)
        dup[u]=u+weights@np.maximum(arr,0)
    return dup

def summary(UL,LL,lo=.99,hi=1.02):
    print("overlap",overlap(UL),"sum",np.round([weights@UL,weights@LL],4))
    print("bias",np.round(list(dual(UL,LL,lo,hi).values()),5))
    print("near",np.round(UL[radius-27:radius+28:9],7),np.round(LL[radius-27:radius+28:9],7))

def newrates(a,b,A,mu,muothers,m2=10000):
    M,E2,m,s=eventbound(A)
    u,l=linear_bounds(min(M,mu),min(m2,E2))
    u1,l1=linear_bounds(min(m,muothers),s)
    top=np.choose(cl,[u,b*u1,a*u1])*d/e+34000*2.2e-12/A
    bot=np.choose(cl,[l1,.5*l1,.374*l1])*d/e-34000*2.2e-12/A
    bot[cl==0]=(l*d/e-34000*2.2e-12/A)[cl==0]
    return top,np.maximum(bot,0)

def reach(H,H_prev,a,lo,hi,mu,muoth,r0,r3,steps=7):
    U=H.copy()
    top,bot=newrates(r0,r3,lo,mu,muoth)
    C=H_prev*a/lo
    for i in range(steps):
        win=np.where(U[None,:]>=bot[:,None],U[None,:],C[None,:])
        new=top+(ps*np.minimum(U[:,None],win)).sum(axis=1)
        U=np.minimum(U,new)
    return U,bot,top

def optimize_bias(UL,LL,lo=.99,hi=1.02,parts=12,step=1,us=range(5),clss=0):
    # take h/A in [l,u], split, combine lower and upper bounds for the numerator
    ws=weights*(g<=[9,3,1][clss])
    va=np.zeros(len(us))
    for i in range(step):
        uA=lo+(hi-lo)*(i+1)/step
        lA=lo+(hi-lo)*i/step
        vals=[]
        for j in range(parts):
            lower=LL+(UL-LL)*(j/parts)
            upper=LL+(UL-LL)*((j+1)/parts)
            bounds=hsup(upper*uA,lower*lA)/lA
            vals.append([bounds+np.where(sdef>y,upper,lower)*(sdef-y) for y in us])
        va=np.maximum(va,np.array(us)+np.maximum(0,np.max(vals,axis=0))@ws/[1,.50,.374][clss])
    return va

if __name__=="__main__":
    for a in [.0001,.1,.8,.995]:print("event",a,eventbound(a))
    for m in [5.5,6,6.5,7]:
        print("mean",m,"r",improve(-18,m))
    H,a,b=crude(.0001,True)
    au,al=rate(a,b,.97)
    summary(H,al)

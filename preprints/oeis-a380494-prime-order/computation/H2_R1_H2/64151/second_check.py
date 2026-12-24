"""Second A380494 check using Python and NumPy integer arrays.

This program has no local imports. It uses a different recurrence for
decimal probabilities, a divisor transform for the free fraction, and a
quadratic bound in place of the valuation-atom calculation.
"""
import math
from functools import lru_cache
from fractions import Fraction
import numpy as np

e=32077
D=e-18
J=range(30277,33878)
size=len(J)
H=10**9
Q=10**12
den=10000
rho=Fraction(e*1648564,10**9)
pstar=rho/e
zvals=range(-135,136)
types=[0 if f%9==1 else 1 if f%3==1 else 2 for f in J]
amin=(10000,4990,3740)
err=120                          # 1.2e-7 in units of 1/H
idx=J.index(D)
R=J.index(e)
I=range(size)


def ceildiv(x,y):
    return -(-x//y)


def assert_primes():
    sieve=bytearray(64154)
    for p in range(2,254):
        if not sieve[p]:
            sieve[p*p::p]=b"\x01"*((64153-p*p)//p+1)
    assert not any(sieve[x] for x in (64151,64153,e))
    n=10%e
    j=1
    while n!=1:
        n=n*10%e
        j+=1
    assert j==891 and 7128%j==0
    prod=10**20
    for p in range(2,len(sieve)):
        if not sieve[p]:
            l,h=10**8,10**13
            target=10**80*p**7
            while h-l>1:
                m=(l+h)//2
                if m**10<=target:
                    l=m
                else:
                    h=m
            assert l**10<=target<(l+1)**10
            prod=ceildiv(prod*(l+10**8),l-10**8)
    assert prod**10*10**130<6**10*10**(200+234)
    assert math.lcm(*J,9)<10**5910
    print("prime and period checks passed, scaled Euler product",prod)


def decimal(k,width):
    """Use zF'/F = k z/(1-z) - 10k z^10/(1-z^10)."""
    n=9*k//2
    total=1
    prefix=[1]+[0]*9
    vals=[]
    for i in range(1,n+1):
        c,r=divmod(k*(total-10*prefix[i%10]),i)
        assert not r and c>0
        total+=c
        prefix[i%10]+=c
        if i>=n-width:
            vals.append(c)
    assert 2*total-vals[-1]==10**k
    return vals[::-1]


def probabilities():
    w=decimal(7128,1800)
    tail=10**7128-w[0]-2*sum(w[1:])
    assert (2*tail+2*w[-1])*10**13<3*10**7128
    k=7098
    v=decimal(k,1935)
    g=[i*Q*pstar.denominator//(10**k*pstar.numerator) for i in v]
    assert g[0]+1<=Q and all(g[i]>=g[i+1] for i in range(len(g)-1))
    delta=max(g[abs(z-18)]-g[abs(z)]+1-302000000*z-356000*z*z for z in zvals)
    assert delta<=-2745000000
    print("probabilities verified; quadratic intercept in 10^-12",delta)
    return g


def missing_fraction():
    """-log(1-x) <= x+x^2 for x<=1/2. Evaluate sums of gcd and gcd^2
    by the identities sum_{d | n} J_k(d)=n^k for k=1,2."""
    m=64153
    unit=10**16
    expo=[0]*(m+1)
    for k in (1,2):
        a=[i**k for i in range(J.stop)]
        for d in range(1,J.stop):
            for j in range(2*d,J.stop,d):
                a[j]-=a[d]
            start=ceildiv(J.start,d)*d
            v=a[d]*sum(ceildiv(unit,f**k) for f in range(start,J.stop,d))
            if d in J:
                v-=unit
            for j in range(d,m+1,d):
                expo[j]+=v
    assert 0<=min(expo) and max(expo)*100<526*unit
    # (1-z/4096)^4096 <= exp(-z), always rounding down.
    def low(num):
        w=unit-ceildiv(num,4096)
        for _ in range(12):
            w=w*w//unit
        return w
    assert 200*low(max(expo))>unit
    print("free fraction >=",low(max(expo)),"/ 10^16")
    return [low(expo[f])//10**4 for f in J]


def law30():
    # Direct binomial expansion of (1-z^10)^30/(1-z)^30
    vals=[sum((-1)**j*math.comb(30,j)*math.comb(29+i-10*j,29)
              for j in range(i//10+1)) for i in range(271)]
    assert min(vals)==1 and sum(vals)==10**30
    return vals


counts=law30()


@lru_cache(maxsize=None)
def rough(lo,t):
    out=[]
    for k in (1,2):
        caps=[]
        for c in range(0,137):
            pos=sum(w*(max(0,(135-i)**k-c**k)+max(0,(134-i)**k-c**k))
                    for i,w in enumerate(counts))
            caps.append(c**k+math.ceil(rho*den**2*pos/(lo*amin[t]*10**30)))
        out.append(min(caps))
    return out[0]*100,out[1]


@lru_cache(maxsize=None)
def low_moments(m):
    """Conditional digit sums, accumulating high digits first modulo m."""
    # Python integers. Every state stores count, sum, sum of squares.
    cells={0:(1,0,0)}
    for _ in range(15):
        result={}
        for r,(n,s,t) in cells.items():
            for a in range(10):
                y=(r*10+a)%m
                b,c,d=result.get(y,(0,0,0))
                result[y]=(b+n,c+s+a*n,d+t+2*a*s+a*a*n)
        cells=result
    n,s,t=cells[0]
    assert n*m==10**15
    return n,135*n-2*s,135**2*n-540*s+4*t


low_mod=[math.gcd(f,10**15) for f in J]


def high_table():
    # Moments for prefixes with endpoints i/10000. Eleven other high
    # digits are still uniform, with variance 33*11/4.
    a=[0]; b=[0]
    for i in range(10200):
        x=36-2*sum(map(int,str(i)))
        a.append(a[-1]+x)
        b.append(b[-1]+x*x+33*11)
    assert a[10000]==0 and b[10000]==33*15*10000
    return a,b


high1,high2=high_table()


@lru_cache(maxsize=None)
def high_objective(m,price):
    # 10^6 times 2*10000*integral(B'(t)+delta-price) at each grid point.
    n,s,_=low_moments(m)
    return np.array([ceildiv((a-2*i*price)*10**6*n+i*s*10**6,n)
                     for i,a in enumerate(high1)],dtype=np.int64)


def tight(lo,hi,upper,lower,parts):
    # A coarse upper cover on each h gives an upper bound for E Z^2.
    sec=0
    prices=(3,4,1)
    mass=[0,0,0]
    for i,f in enumerate(J):
        n,b,c=low_moments(low_mod[i])
        g=math.gcd(f,9)
        h=min(10200,ceildiv(int(upper[i])*hi,H))
        # Round each second moment contribution upward at 10^-6.
        num=n*high2[h]+2*b*high1[h]+h*c
        sec+=ceildiv(10**6*g*num,4*n*f*lo)
    for k in range(parts):
        l=lo+(hi-lo)*k//parts
        r=lo+(hi-lo)*(k+1)//parts
        sums=[0,0,0]
        for i,f in enumerate(J):
            x=min(int(lower[i])*l//H,10200)
            y=min(ceildiv(int(upper[i])*r,H),10200)
            g=math.gcd(f,9)
            assert x<=y
            for t in range({1:3,3:2,9:1}[g]):
                u=high_objective(low_mod[i],prices[t])
                # On each cell, the missing 11 digits can contribute
                # at most 25/18 of its length to the integral.
                val=max(0,int(u[x:y+1].max())+2777778)
                sums[t]+=ceildiv(val*g*10**4,f)
        for t in range(3):
            term=math.ceil(100*rho*sums[t]/(2*10**6*l*amin[t]))
            mass[t]=max(mass[t],100*prices[t]+term)
    return mass,math.ceil(rho*sec/10**6)


def quad(row):
    b=row[135]
    m=(row[134]-row[136])//2
    lu=lv=0
    for z,y in zip(zvals,row):
        if z:
            r=y-b+z*m
            lu=max(lu,ceildiv(r,z*z))
            lv=min(lv,r//(z*z))
    return b,-m,lu,lv,max(row),min(row)


def envelopes(g):
    abs_list=[]
    against={}
    for f in J:
        row=[g[abs(f-e+z)] for z in zvals]
        abs_list.append(quad(row))
        if f%9==1:
            against[f]=quad([f*v-D*g[abs(z-18)] for z,v in zip(zvals,row)])
    return abs_list,against


def coefficients(raw,lo,bounds,better=None):
    assert all(a>=b for a,b in zip(bounds,amin))
    means,seconds=map(list,zip(*(rough(lo,t) for t in range(3))))
    if better is not None:
        means,seconds[0]=better
    ub=[]; lb=[]
    for i,f in enumerate(J):
        t=types[i]
        val,slope,cu,cl,high,low=raw[i]
        top=1+min(high,val+ceildiv(max(slope,0)*means[t],100)+cu*seconds[t])
        bot=max(low,val+min(0,slope)*means[t]//100+cl*seconds[t])
        margin=ceildiv(err*den,lo)
        ub.append(ceildiv(f*H*top*bounds[t],e*Q*den)+margin)
        lb.append(max(0,(f*H*bot*amin[t])//(e*Q*den)-margin))
    return np.array(ub,dtype=np.int64),np.array(lb,dtype=np.int64),means,seconds


def thresholds():
    out=[]
    for f in J:
        if f%9!=1:
            out.append(8*H//10-1)
            continue
        a=[pow(10,i,f) for i in range(7128)]
        y=pow(10,7128,f)-1
        seen=set(a)
        lo=2*H
        if any((y-r)%f in seen for r in seen):
            lo=H-3
        for i in range(7120,7128):
            if (y-a[i])%f in seen:
                lo=min(lo,H-2-10**(i-7119))
            for j in range(i,7128):
                if (a[i]+a[j]-y)%f==0:
                    lo=min(lo,H-1-10**(i-7119)-10**(j-7119))
        out.append(lo)
    return np.array(out,dtype=np.int64)


class Overlap:
    def __init__(self):
        self.d=np.arange(J.start,J.stop,dtype=np.int64)
        self.g=np.gcd(self.d,9)
        self.common=np.gcd(self.d[:,None],self.d)
        np.fill_diagonal(self.common,0)
        self.record=np.zeros((size,size),dtype=np.int64)

    def update(self,U,V,lo=0,need_cross=False):
        assert 0<=int(U.min()) and int(U.max())<=300*H
        assert int(self.record.max())<4*H
        cross={3:0,9:0}
        sums=np.zeros(size,dtype=np.int64)
        for istart in range(0,size,160):
            ss=slice(istart,min(size,istart+160))
            cap=np.minimum(U[ss,None],U)
            if lo:
                earlier=(self.record[ss,:]*den+lo-1)//lo
                np.minimum(cap,earlier,out=cap,where=U<V[ss,None])
            charge=(cap*self.common[ss,:]+self.d-1)//self.d
            sums[ss]=charge.sum(axis=1)
            if need_cross:
                for k in (3,9):
                    vals=charge[:,self.g<k].sum(axis=1)
                    for j,n in enumerate(vals,istart):
                        if self.g[j]==k:
                            cross[k]+=math.ceil(rho*(k*int(n))/J[j])
        return sums,cross[9],cross[3]

    def store(self,U,V,hi,allowed):
        assert 0<=int(U.min())<=int(U.max())<3*H
        end=(U*hi+den-1)//den
        # Use the sharper comparisons also in the D row of the matrix.
        eligible=U>=V[:,None]
        eligible[idx]&=allowed
        np.maximum(self.record,end,out=self.record,where=eligible)
        return int(((self.record[idx]*self.common[idx]+self.d-1)//self.d).sum())


def run():
    assert_primes()
    g=probabilities()
    fr=missing_fraction()
    raw,pairs=envelopes(g)
    # A lower bound by checking the eight leading positions explicitly.
    y=thresholds()
    print("least D candidate times 10^9",y[idx])
    table=Overlap()
    alpha=[10000]*3
    rawup,_,_,_=coefficients(raw,1,alpha)
    ground=np.array([ceildiv(int(x)*10**12,f) for x,f in zip(rawup,fr)],dtype=np.int64)
    for it in range(23):
        err1,r,s=table.update(ground,None,need_cross=True)
        ground=np.minimum(ground,rawup+err1)
        alpha[1]=min(alpha[1],6250+ceildiv(7500*r,H)+1)
        alpha[2]=min(alpha[2],ceildiv(3750*(H+r+s),H)+1)
        rawup,_,_,_=coefficients(raw,1,alpha)
    print("global maximum and weight bounds",int(ground.max()),alpha)
    assert int(ground.max())*10<13*H
    z=np.zeros(size,dtype=np.int64)
    table.store(ground,z,1,np.ones(size,dtype=bool))
    _,lower,_,_=coefficients(raw,8000,alpha)
    assert int(lower[R])*10200>=den*H
    cuts=(1,25,400,1800,5500,7800,9500,9900,10200)
    for lo,hi in zip(cuts,cuts[1:]):
        U=ground.copy()
        better=None
        for count,parts in [(6,0)]+([(5,2)] if lo>=5500 else [])+([(4,6)] if lo>=9500 else []):
            if parts:
                better=tight(lo,hi,U,V,parts)
            r,V,means,m2=coefficients(raw,lo,alpha,better)
            for _ in range(count):
                charge,_,_=table.update(U,V,lo)
                U=np.minimum(U,r+charge)
        assert np.all(U>=V)
        charge,_,_=table.update(U,V,lo)
        t=means[0]
        m=m2[0]
        allow=np.ones(size,dtype=bool)
        for f,(val,slope,cu,_,_,_) in pairs.items():
            rate=val+f+ceildiv(max(0,slope)*t,100)+cu*m
            allow[f-J.start]=ceildiv(rate*H,e*Q)+ceildiv(2*err*den,lo)+int(charge[f-J.start])>=0
        cost=table.store(U,V,hi,allow)
        share=min(hi,ceildiv(H*den,int(V[R]))) if V[R]>0 else hi
        final=(share*U+den-1)//den
        delta=-2745000000+3020000*t+356000*m
        if delta<0:
            assert delta>-Q
            final[idx]=min(final[idx],ceildiv((Q+delta)*D*H,e*Q)+cost+2*err)
        gaps=y-final
        print("range",lo,hi,"Z",t,m,"D skips",cost,"D",int(final[idx]),
              "max",int(final.max()),"least gap",int(gaps.min()),"at",J[int(gaps.argmin())],flush=True)
        assert int(final.max())+H//100000<101*H//100
        assert 100000*int(final[idx])<=99887*H
        assert int(gaps.min())>H//100000
        assert all(f==e or math.gcd(f,10)>1
                   for f in J if int(final[f-J.start])*100000>99999*H)
    print("second check passed")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Python assertions are required")
    run()

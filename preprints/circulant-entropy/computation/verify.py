"""Integer proof of the one-variable analytic and arithmetic bounds in Proof.md.
Use Python >=3.10. No third-party packages needed.
"""
import json
from math import factorial, comb
from fractions import Fraction as F
from pathlib import Path

def need(ok):
    if not ok: raise ArithmeticError("certificate failed")

# Each interval has two integer endpoints, in units of 2^-144.
B=144
S=1<<B

def raw(l,h):
    a=object.__new__(R)
    a.l=l
    a.h=h
    return a

class R:
    __slots__=('l','h')
    def __neg__(x):
        return raw(-x.h,-x.l)
    def __add__(x,y):
        if type(y) is int:
            z=y<<B
            return raw(x.l+z,x.h+z)
        if type(y) is not R:return NotImplemented
        return raw(x.l+y.l,x.h+y.h)
    __radd__=__add__
    def __sub__(x,y):
        if type(y) is int:
            z=y<<B
            return raw(x.l-z,x.h-z)
        if type(y) is not R:return NotImplemented
        return raw(x.l-y.h,x.h-y.l)
    def __rsub__(x,y):
        if type(y) is not int:return NotImplemented
        z=y<<B
        return raw(z-x.h,z-x.l)
    def __mul__(x,y):
        if type(y) is int:
            if y>=0:return raw(y*x.l,y*x.h)
            return raw(y*x.h,y*x.l)
        if type(y) is not R:return NotImplemented
        a=x.l; b=x.h; c=y.l; d=y.h
        if a>=0:
            if c>=0:l,h=a*c,b*d
            elif d<=0:l,h=b*c,a*d
            else:l,h=b*c,b*d
        elif b<=0:
            if c>=0:l,h=a*d,b*c
            elif d<=0:l,h=b*d,a*c
            else:l,h=a*d,a*c
        else:
            if c>=0:l,h=a*d,b*d
            elif d<=0:l,h=b*c,a*c
            else:l,h=min(a*d,b*c),max(a*c,b*d)
        return raw(l>>B,-((-h)>>B))
    __rmul__=__mul__
    def __truediv__(x,y):
        if type(y) is int:
            need(y>0)
            return raw(x.l//y,-(-x.h//y))
        return x*y.inv()
    def __rtruediv__(x,y):
        return x.inv()*y
    def inv(x):
        need(x.l>0)
        return raw(S*S//x.h,-(-S*S//x.l))
    def pos(x):
        return raw(max(x.l,0),max(x.h,0))
    def abs(x):
        return pt(max(-x.l,x.h))
    def upper(x):
        return pt(x.h)
    def lower(x):
        return pt(x.l)
    def sq(x):
        l=x.l*x.l
        h=x.h*x.h
        return raw(0 if x.l<=0<=x.h else min(l,h)>>B,-((-max(l,h))>>B))
    def mid(x):
        return pt((x.l+x.h)//2)


def pt(t):
    return raw(t,t)
zero=pt(0)
one=pt(S)
def q(n,d):
    return (one*n)/d


def above(x,y):
    return x.l>y.h

def small(x,n=1):
    return raw(x.l-n,x.h+n)

def expi(z):
    # Over [-128,128], Taylor at z/128 through 35, then 7 squarings.
    if z.h<=-128*S:return raw(0,S>>128)
    need(z.l>=-128*S and z.h<=128*S)
    x=z/128
    y=one
    for j in range(35,0,-1):
        y=1+x*y/j
    y=small(y,256)
    for _ in range(7): y=y.sq()
    return y

def atan_inv(n):
    need(n>=5)
    w=sum(q((-1)**k,n**(2*k+1)*(2*k+1)) for k in range(40))
    return small(w)

def trig(x):
    # Return sin and cos of x with |x|<=4. Degree 69/68.
    need(x.abs().h<=4*S)
    y=-x.sq()
    a=b=one
    for i in range(34,0,-1):
        a=1+y*a/((2*i)*(2*i+1))
        b=1+y*b/((2*i-1)*(2*i))
    return small(a*x),small(b)

def log1p_pos(v):
    # Alternating sum through degree 13, an upper bound.
    need(0<=v.l and v.h<=S//4)
    e=zero
    for j in range(13,0,-1):e=q(1,j)-v*e
    return (v*e).upper()

def neglog1m(v):
    need(0<=v.l and 10*v.h<=S)
    e=q(2,15)
    for j in range(14,0,-1): e=q(1,j)+v*e
    return (v*e).upper()

need(3*S<256*factorial(36))
need(S<5**81 and S*4**69<factorial(69))
pi=16*atan_inv(5)-4*atan_inv(239)
ln2=small(2*sum(q(1,(2*k+1)*3**(2*k+1)) for k in range(50)))
need(S<3**100)
e=expi(one)
need(above(pi,q(31415,10000)) and above(q(31416,10000),pi))
need(above(ln2,q(69314,100000)) and above(q(69315,100000),ln2))
need(above(q(27183,10000),e) and above(e,q(27,10)))
# For Gaussian coefficients A <= 4.401 the peripheral log-ratio has
# second derivative <= -9 on each unit lobe.
need(above(2*pi.sq()+pi.sq()/8-2*(pi/128/trig(pi/128)[0]).sq()-q(8802,1000),9*one))
need(above(pi.sq().sq()/96,one))
B2=pi.sq()*6485/16384

def centre(A,atoms):
    g0=m2=zero
    for t,w in atoms:
        v=w*expi(-A*t.sq())
        g0=g0+v
        m2=m2+v*t.sq()
    h2=m2/g0
    k=A-B2-2*A.sq()*h2
    b=1-4*A.sq().sq()*h2.sq()/3
    need(b.l>0)
    # F/G <= exp(k_+^2 / (4b)) / g0
    need(above(g0,expi(k.pos().sq()/(4*b))))

def lobe(n,A,atoms,num):
    # Compare on (n,n+1) via strict log concavity at one witness.
    need(n*10**8<num<(n+1)*10**8)
    x=q(num,10**8)
    a,b=trig(pi*(x-n))
    c,d=trig(pi*x/128)
    v,u=trig(pi*(x-4*(n//4))/4)
    F0=(a*u/(128*c)).sq()
    L=2*pi*b/a-(pi/64)*d/c-(pi/2)*(v*u)/u.sq()
    G=Gp=zero
    # Dropping positive terms only makes the check stronger. Use the
    # same fixed subset throughout this unit interval.
    for t,w in atoms:
        if abs(2*t.l-(2*n+1)*S)>=9*S:continue
        l=x-t
        r=x+t
        p=w*expi(-A*l.sq())/2
        z=w*expi(-A*r.sq())/2
        G=G+p+z
        Gp=Gp-2*A*(l*p+r*z)
    D=L-Gp/G
    need(above(G,F0*expi(D.sq()/18)))

def kernel():
    arr=json.loads(Path(__file__).with_name('gaussians.json').read_text(encoding='ascii'))
    need(len(arr)==128)
    cost=zero
    for j,(a,points,ys) in enumerate(arr,1):
        need(type(a) is int and 0<a<4401000000)
        need((10*a)**128>=(11*10**9)**128*4**j)
        A=q(a,10**9)
        need(len(ys)==63 and all(type(v) is int for v in ys))
        need(all(type(t) is int and type(w) is int and w>0 and t>=0 for t,w in points))
        atoms=[(q(t,32),q(w,10**12)) for t,w in points]
        total=sum(w for t,w in atoms)
        cost+=log1p_pos(total-1)
        centre(A,atoms)
        for n,num in enumerate(ys,1):lobe(n,A,atoms,num)
    need(above(q(44,1000),cost/128))
    print('PASS: 128 central and 8064 peripheral intervals; mean log mass < 0.044')

def geometry():
    # The normalized multiplier in the Gaussian bound is at least
    # 5.15 even after both exp(-log(2)/m) adjustments.
    lam=q(43,400)
    gamma=q(90112,5)
    need(above(gamma,400**2*lam) and above(420**2*lam,gamma))
    need(above(lam*gamma*(1-2*ln2/1000000).sq(),(q(515,100)*pi*e).sq()))
    need(above(q(582,10000),3*lam/(8*ln2)))
    n=4096
    z=zero
    for i in range(n):
        t=q(515,100)*expi((2*i-n)*ln2/n)
        z=z+neglog1m(expi(-t))
    need(above(q(334,10000),2*z/n))
    need(above(ln2-q(582+441+334,10000),q(557,1000)))
    need(above(q(557*511,1000*512*8),ln2/10+q(1,10000)))
    need(above(expi(11*one),64*420*one))
    need(above(expi(q(3*250,100)),750*one))
    print('PASS: scales, integral of the stable-filtration bound, and entropy margin')

def finite():
    need(all(pow(2,p-1,p*p)!=1 for p in range(3,1024,2)
             if all(p%t!=0 for t in range(2,p))))
    need(2**51*comb(22,11)**20 <= 4**220)
    need(F(22,2**15)<F(1,1000))
    need(F(999,1000)*F(51,20)*(F(1,25)-F(1,30000))>F(1,10))
    need(22*(F(1,25)+F(15,30000))<1)
    need(2**15>30000)
    need(250*3<2**10)
    print('PASS: primes through 1023 and small-size estimates')

if __name__=='__main__':
    kernel()
    geometry()
    finite()

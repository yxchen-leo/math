"""Independent integer-interval check of Sections 4–7 of Proof.md.

Run python3 verify_exact.py next to centre.py. No packages required.
Only the proposal of cuts uses approximate math functions. All accepted
bounds use integer operations with explicit outward rounding. An optional
pair of command-line arguments k n checks the a interval [k/n,(k+1)/n],
where n must be a power of two.
"""
import sys
from fractions import Fraction
from math import log, exp
import centre
from math import factorial

def need(ok):
    if not ok:
        raise ArithmeticError("certificate failed")

# Each interval has two integer endpoints, in units of 2^-112.
B=112
S=1<<B

def raw(l,h):
    a=object.__new__(R)
    a.l=l
    a.h=h
    return a

def rational(x):
    a=Fraction(x)*S
    return raw(a.numerator//a.denominator,-(-a.numerator//a.denominator))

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
    def __repr__(x):
        return '[%.16g,%.16g]'%(x.l/S,x.h/S)

def pt(t):
    return raw(t,t)
zero=pt(0)
one=pt(S)
def q(n,d):
    return (one*n)/d

def sqrtq(y):
    from math import isqrt
    t=isqrt(y.l*S)
    h=isqrt(y.h*S)+1
    need(t>=0 and t*t<=y.l*S<=y.h*S<h*h)
    return raw(t,h)

def abscissa(j):
    if j==2:return (zero,q(128,225))
    t=sqrtq(70*one)*(1 if j in (0,4) else -1)
    return (sqrtq((35+2*t)/63)*(-1 if j<2 else 1),(322-13*t)/900)
gauss=tuple(abscissa(j) for j in range(5))

def exponential(z):
    # For |x|<=1, the degree-29 error is <=3/30! < 2^-104.
    if z.h<-80*S:return raw(0,S>>80)
    need(z.h<=64*S)
    under=z.l<-80*S
    x=raw(max(-80*S,z.l),z.h)/128
    y=one
    for i in range(29,0,-1):
        y=1+x*y/i
    y=y+raw(-256,256)
    for _ in range(7):
        y=y.sq()
    return raw(0 if under else y.l,y.h)

# Positive series with the remainder coefficient of z^31 bounded by 1.
odd={j:tuple(q(1,2*i+j) for i in range(30,-1,-1)) for j in (1,3)}
def series(z,j):
    need(z.l>=0 and 4*z.h<=S)
    y=raw(0,S)
    for a in odd[j]:
        y=a+z*y
    return y

ln2=2*q(1,3)*series(q(1,9),1)
def ln(x):
    need(x.l>0)
    k=x.h.bit_length()-1-B
    w=x/(1<<k) if k>=0 else x*(1<<(-k))
    t=(w-1)/(w+1)
    return 2*t*series(t.sq(),1)+k*ln2

def g(c,x):
    z=c*x
    if z.l>=-(S//2) and z.h<=S:
        w=(2+z).inv()
        r=z*w
        return x.sq()*(-w+2*r*w.sq()*series(r.sq(),3))
    return (ln(1+z)-z)/c.sq()
def gc(c,x):
    if c.h==c.l==0:return x*x.sq()/3
    return (-2*g(c,x)-x.sq()/(1+c*x))/c

rho0=rational('.8955309512089')
h0=q(29,50)
need(Fraction(3,1)/factorial(30)<Fraction(1,1<<104))
need(centre.R>Fraction(rho0.h,S))
need(Fraction(1,63)/(1-Fraction(1,4))<1)

# The only floating-point part, used only to propose cuts.
def proposer(box):
    a,b,c=((x.l+x.h)/(2*S) for x in box)
    m=max(0,1-a*a-b*b)
    L,R=1/max(.2,a),1/max(.2,b)
    def f(x):
        t=c*x
        if min(1+a*x,1-b*x,1+t)<=0:return 0.
        z=(log(1+t)-t)/(c*c) if abs(t)>.001 else -x*x*(.5-t*(1/3-t*(.25-t*(.2-t/6))))
        return (1+a*x)*(1-b*x)*exp((b-a)*x+m*z)
    def obj(l,r):
        l=min(L,max(l,.6));r=min(R,max(r,.6))
        u,v=f(-l),f(r)
        q=max(u,v)
        if q>.356:return (20+q+.1*(u+v),l,r)
        U,V=1/(1-u),1/(1-v)
        K=(l+r)*(1-q*q/((1-q)*(.58-q)))
        return (l*U+r*V+1.25*(U-V)**2/K,l,r)
    l=min(L,1.63843+.09*(a-.41665)+.61*(b-.41665)-.43*c)
    r=min(R,1.63843+.61*(a-.41665)+.09*(b-.41665)+.43*c)
    while f(-l)>.30 and l<L:l=min(L,l+.07)
    while f(r)>.30 and r<R:r=min(R,r+.07)
    size=max(t.h-t.l for t in box)/S
    s=max(.00005,min(.09,size+.4*(abs(a-.41665)+abs(b-.41665)+c)))
    x,y,z=obj(l,r),obj(l-s,r),obj(l,r-s)
    for _ in range(65):
        x,y,z=sorted([x,y,z])
        if z[0]-x[0]<1e-15:break
        v=.5*(x[1]+y[1]);w=.5*(x[2]+y[2])
        t=obj(2*v-z[1],2*w-z[2])
        if t[0]<x[0]:
            z=min(t,obj(3*v-2*z[1],3*w-2*z[2]))
        elif t[0]<y[0]:
            z=t
        else:
            z=min(z,t)
            t=obj(.5*(v+z[1]),.5*(w+z[2]))
            if t[0]<z[0]:
                z=t
            else:
                y,z=obj(v,w),obj((x[1]+z[1])/2,(x[2]+z[2])/2)
    _,l,r=x
    if l>=L-1e-8 and box[0].l>.45*S:l=(1+1e-12)*S/box[0].l
    if r>=R-1e-8 and box[1].l>.45*S:r=(1+1e-12)*S/box[1].l
    # Return dyadic numbers. The following calculation rechecks everything.
    return pt(int(l*S)),pt(int(r*S))

def endpoints(x):
    return x.lower(),x.upper()

def chord(b0,b1,x,y):
    d=((b0-b1)*(y-x)).pos()/4
    return b0*x+d,b1*y+d

def majorize(box,x):
    a,b,c=box
    if (1+a*x).h<=0 or (1-b*x).h<=0:return (zero,)*8
    c0=c.lower() if x.h<0 else c.upper()
    if (1+c0*x).l<S//10000000:return None
    h=g(c0,x)
    slope=gc(c0,x)
    L=[(1+t*x).pos() for t in endpoints(a)]
    R0=[(1-t*x).pos() for t in endpoints(b)]
    out=[]
    for t in endpoints(c):
        H=h+(t-c0)*slope
        if H.h>=0:return None
        u=[]
        for v in endpoints(b):
            row=[]
            for w in endpoints(a):
                z=(v-w)*x+(1-w.sq()-v.sq())*H
                if z.h>20*S:return None
                row.append(exponential(z))
            u.append(chord(*L,*row))
        T=[chord(*R0,u[0][j],u[1][j]) for j in (0,1)]
        out.extend(T[i][j] for j in (0,1) for i in (0,1))
    return out

def area(box):
    l,r=proposer(box)
    need(l.l==l.h and r.l==r.h and min(l.l,r.l)>0 and max(l.h,r.h)<6*S)
    u=majorize(box,-l)
    v=majorize(box,r)
    if u is None or v is None:return None
    m=pt(max(z.h for z in (*u,*v)))
    if m.h>=h0.l:return None
    K=(l+r)*(1-m.sq()/((1-m)*(h0-m)))
    if K.l<=0:return None
    p=5/(4*K)
    out=[]
    for x,y in zip(u,v):
        t=(one,(1-x.upper()).inv())
        w=(one,(1-y.upper()).inv())
        out.append(max((l*i+r*j+p*(i-j).sq()).h for i in t for j in w))
    return out

# Bounds for the quadrature and integrand. The differentiation
# recurrence uses absolute upper bounds, hence only additions and
# products of nonnegative numbers after the initial intervals.
def tenth(box,M,X):
    a,b,c=box
    v=1+c*X
    need(v.l>0)
    z=[zero,(b-a-M*X/v).abs()]
    coeff=M.upper()/v.lower().sq()
    factor=c.upper()/v.lower()
    for j in range(2,11):
        z.append(coeff)  # |Z^(j)|/(j-1)! for the logarithmic factor
        coeff=coeff*factor
    if X.l>=0:
        y=g(c.upper(),X.lower())
    else:
        need(X.h<=0)
        y=g(c.lower(),X.upper())
    E=[exponential(((b-a)*X+M*y).upper()).upper()]
    for j in range(1,11):
        E.append(sum(z[k]*E[j-k] for k in range(1,j+1))/j)
    return ((1+a*X)*(1-b*X)).abs()*E[10]+(a-b-2*a*b*X).abs()*E[9]+(a*b).abs()*E[8]

class Integral:
    def __init__(self,box):
        self.box=box
        self.a,self.b,self.c=map(endpoints,box)
        self.M=(1-box[0].sq()-box[1].sq()).pos()
        self.a0=box[0].mid()
        self.b0=box[1].mid()
        self.m0=1-self.a0.sq()-self.b0.sq()
        self.ha=(box[0]-self.a0).sq().upper()
        self.hb=(box[1]-self.b0).sq().upper()
        self.size=pt(max(x.h-x.l for x in box))
        self.goal=q(18,1000)*self.size.sq()
        self.P=[zero]*8
        self.error=0
    def point(self,x,w):
        G=[g(c,x) for c in self.c]
        Z=[(self.b0-self.a0)*x+self.m0*h for h in G]
        ref=pt(max(-80*S,min(12*S,(Z[0].l+Z[1].l)//2)))
        W=w*exponential(ref)
        L=[1+a*x for a in self.a]
        U=[1-b*x for b in self.b]
        ix=0
        for k in (0,1):
            P=-x-2*self.a0*G[k]
            Q=x-2*self.b0*G[k]
            e=self.ha*(x*P).pos()
            f=self.hb*(-x*Q).pos()
            A=[1+(Z[k]-ref)+P*(t-self.a0) for t in self.a]
            for j in (0,1):
                D=Q*(self.b[j]-self.b0)
                for i in (0,1):
                    T=L[i]*U[j]*(A[i]+D)-e*U[j]-f*L[i]
                    self.P[ix]=self.P[ix]+W*T
                    ix+=1
        need(ix==8)
    def panel(self,l,h):
        global panels
        need(l<h)
        d=pt(h-l)
        d2=d.sq()
        E=d2.sq().sq()*d2*d*tenth(self.box,self.M,raw(l,h))/698544
        if E.h>(self.goal*d).l:
            m=(l+h)//2
            self.panel(l,m)
            self.panel(m,h)
            return
        panels+=1
        self.error+=E.h
        y=pt(l+h)
        for t,w in gauss:
            self.point((y+d*t)/2,w*d/2)
    def bounds(self):
        a,b,c=self.box
        L=min(10*S,S*S//max(1,a.h),(S-min(3*S//50,2*self.size.h//5))*S//max(1,c.h))-1
        H=min(10*S,S*S//max(1,b.h))-1
        need(min(L,H)>0 and a.h*L<S*S and b.h*H<S*S and c.h*L<S*S)
        self.panel(-L,0)
        self.panel(0,H)
        return [pt(t.l-self.error) for t in self.P]

def test(box):
    global margin
    A=area(box)
    if A is None:return False
    J=Integral(box).bounds()
    need(len(J)==len(A)==8)
    gap=min((2*rho0*s).l-w for s,w in zip(J,A))
    if gap<=0:return False
    margin=min(margin,gap)
    return True

calls=outside=panels=central=verified=0
margin=S
al=rational('.41645').l
au=rational('.41685').h
cu=rational('.0002').h
def search(box,depth=0):
    global calls,verified,central,outside
    calls+=1
    if calls%1000==0: print('boxes',calls,'verified',verified,'panels',panels,flush=True)
    a,b,c=box
    if c.l>a.h or a.l*a.l+b.l*b.l>S*S:
        outside+=1
        return
    box=(raw(max(a.l,c.l),a.h),b,raw(c.l,min(a.h,c.h)))
    a,b,c=box
    if a.l>=al and b.l>=al and a.h<=au and b.h<=au and c.h<=cu:
        central+=1
        return
    i=max(range(3),key=lambda j:box[j].h-box[j].l)
    z=box[i]
    if z.h-z.l<=S//8 and test(box):
        verified+=1
        return
    if depth>90:
        print(box)
        raise ArithmeticError("inconclusive subdivision")
    m=(z.h+z.l)//2
    need(z.l<m<z.h)
    for t in (raw(z.l,m),raw(m,z.h)):
        search(box[:i]+(t,)+box[i+1:],depth+1)

def remaining(k=0,n=1):
    need(0<=k<n<=256 and (n&(n-1))==0)
    search((raw(S*k//n,S*(k+1)//n),raw(0,S),raw(0,S)))
    print("PASS exact global",k,n,"calls",calls,"verified",verified,"empty",outside,"local",central,
          "panels",panels,"gap >=",margin,"times 2^-112")


# A second-order jet with six mixed/diagonal entries in the order below.
pairs=((0,0),(1,1),(2,2),(0,1),(0,2),(1,2))
class Jet:
    def __init__(self,v,d=(zero,)*3,h=(zero,)*6):
        self.v=v
        self.d=d
        self.h=h
    def __add__(x,y):
        if type(y) is not Jet:
            return Jet(x.v+y,x.d,x.h)
        return Jet(x.v+y.v,tuple(a+b for a,b in zip(x.d,y.d)),
                   tuple(a+b for a,b in zip(x.h,y.h)))
    __radd__=__add__
    def __neg__(x):
        return Jet(-x.v,tuple(-a for a in x.d),tuple(-a for a in x.h))
    def __sub__(x,y):
        return x+(-y)
    def __rsub__(x,y):
        return (-x)+y
    def __mul__(x,y):
        if type(y) is not Jet:
            return Jet(x.v*y,tuple(a*y for a in x.d),tuple(a*y for a in x.h))
        return Jet(x.v*y.v,tuple(a*y.v+b*x.v for a,b in zip(x.d,y.d)),
           tuple(x.h[k]*y.v+y.h[k]*x.v+x.d[i]*y.d[j]+y.d[i]*x.d[j]
                 for k,(i,j) in enumerate(pairs)))
    __rmul__=__mul__
    def unary(x,v,d,h):
        return Jet(v,tuple(d*t for t in x.d),
           tuple(d*x.h[k]+h*x.d[i]*x.d[j] for k,(i,j) in enumerate(pairs)))
    def inv(x):
        v=x.v.inv()
        return x.unary(v,-v.sq(),2*v*v.sq())
    def exp(x):
        v=exponential(x.v)
        return x.unary(v,v,v)

def variable(a,k):
    return Jet(a,tuple(one if j==k else zero for j in range(3)))

def local_test(box):
    a,b,c=(variable(x,j) for j,x in enumerate(box))
    M=1-a*a-b*b
    def Z(x):
        need(x.v.abs().h<3*S and max(d.abs().h for d in x.d)<=S and
             all(h.l==h.h==0 for h in x.h) and c.v.abs().h*100000<21*S)
        y=c*x
        z=Jet(zero)
        for n in range(9,-1,-1):
            z=q(1,n+2)-y*z
        v=-x*x*z
        err=rational('1e-18').h
        eps=raw(-err,err)
        return (b-a)*x+M*(v+Jet(eps,(eps,)*3,(eps,)*6))
    def f(x):
        return (1+a*x)*(1-b*x)*Z(x).exp()
    def enclosure(l,h):
        return raw(rational(l).l,rational(h).h)
    s=enclosure('.4166511195624903','.4166511195624905')
    t=enclosure('1.63843000689522','1.63843000689524')
    rho=raw(rational(centre.R).l,rational(centre.R+Fraction('1e-33')).h)
    l=t+(a-s)*q(1,10)+(b-s)*q(3,5)-c*q(43,100)
    r=t+(a-s)*q(3,5)+(b-s)*q(1,10)+c*q(43,100)
    need(l.v.l>0 and r.v.l>0 and (l.v*a.v).h<S and (r.v*b.v).h<S)
    u=f(-l)
    v=f(r)
    m=pt(max(u.v.h,v.v.h))
    need(m.h<h0.l)
    K=(l.v+r.v)*(1-m.sq()/((1-m)*(h0-m)))
    need(K.l>0 and (5/(4*K)).h<q(11,20).l)
    U=(1-u).inv()
    V=(1-v).inv()
    A=l*U+r*V+(U-V)*(U-V)*q(11,20)
    # Re-evaluate the integral Hessian with a different panel count.
    n=28
    err=rational('0.0000001').h
    need(Fraction(2*n*10**8,698544)*Fraction(5,2*n)**11<Fraction(1,10**7))
    H=[raw(-err,err) for _ in pairs]
    for i,side in enumerate((a,b)):
        length=side.v.inv()
        need(length.h*2<S*5)
        end=length*(2*i-1)
        other=(b,a)[i].v
        H[i]+=(1+other*length)*exponential(Z(Jet(end)).v)*length.sq()*length
        for j in range(n):
            for x,w in gauss:
                h=f(Jet(end*(2*j+1+x)/(2*n))).h
                weight=w*length/(2*n)
                H=[t+weight*s for t,s in zip(H,h)]
    x,y,z,d,e,f0=(2*rho*b0-a0 for a0,b0 in zip(A.h,H))
    minor=x*y-d.sq()
    det=z*minor+2*d*e*f0-x*f0.sq()-y*e.sq()
    need(min(x.l,minor.l,det.l)>0)

def local():
    m=(al+au)//2
    for a in (raw(al,m),raw(m,au)):
        for b in (raw(al,m),raw(m,au)):
            local_test((a,b,raw(0,cu)))
    print("PASS exact local: four positive definite Hessian enclosures")
if __name__=="__main__":
    local()
    if sys.argv[1:]!=['--local']:
        remaining(*(int(x) for x in sys.argv[1:]))

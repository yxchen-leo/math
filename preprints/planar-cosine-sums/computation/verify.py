"""Exact polynomial certificates for the plane-wave inequality, Python 3.10+.
The tests use only integers and fractions. The proof explains the reduction.
"""
from fractions import Fraction as F
from math import comb, factorial


class P(tuple):
    def __new__(cls, a):
        c = [F(a)] if isinstance(a, (F,int)) else list(map(F,a))
        while len(c)>1 and c[-1]==0:
            c.pop()
        return tuple.__new__(cls,c or [F(0)])
    def __add__(a,b):
        b=P(b)
        return P((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
                 for i in range(max(len(a),len(b))))
    __radd__=__add__
    def __neg__(a):
        return P(-t for t in a)
    def __sub__(a,b):
        return a+-P(b)
    def __rsub__(a,b):
        return -a+b
    def __mul__(a,b):
        b=P(b)
        c=[F(0)]*(len(a)+len(b)-1)
        for i,r in enumerate(a):
            for j,s in enumerate(b):
                c[i+j]+=r*s
        return P(c)
    __rmul__=__mul__
    def __truediv__(a,b):
        return a*F(1,b)
    def __pow__(a,n):
        y=P(1)
        for j in range(n):
            y=y*a
        return y
    def __call__(a,x):
        u=0
        for v in a[::-1]:
            u=u*x+v
        return u
    def d(a):
        return P(i*a[i] for i in range(1,len(a)))
    def prim(a):
        return P([0]+[r/(i+1) for i,r in enumerate(a)])


x=P([0,1])
q=P([671655,29803,-11489,5400,-1818,267])/10**6
G=(1+x)*(F(5,2)-x)*q
h=P([31358,-113085,104787,-5574,1205])/100000
H=h.prim()
D=(x+G.d())*(2*x+G.d())-(2+G.d().d())*G
A=F(535,1000)-F(1558,1000)*x+F(2,1000)*x**2+F(7,3)*x**3-x**4
R=F(19,5)
T=P([(-1)**j*R**(2*j)/factorial(2*j) for j in range(7)])
t=F(3,4)
lin=T.d()(t)
quad=(1-T(t)+t*lin)/t**2
Q=T(t)+lin*(x-t)+quad*(x-t)**2
assert Q(0)==1 and Q(t)==T(t) and Q.d()(t)==lin
K=Q-T
fac=x*(x-t)**2
L=P(0)
while len(K)>=len(fac):
    p=(K[-1]/fac[-1])*x**(len(K)-len(fac))
    L=L+p
    K=K-p*fac
assert K==P(0)
assert (1+2*T(t))/3 < -F(13,40)


def positive(p,l=-1,u=F(5,2),n=64):
    """Strict positivity of p on [l,u] via nonnegative Bernstein bases."""
    d=len(p)-1
    step=(u-l)/F(n)
    low=None
    for j in range(n):
        a=p(l+step*(j+x))
        assert len(a)==len(p)
        for k in range(d+1):
            c=sum(a[i]*F(comb(k,i),comb(d,i)) for i in range(k+1))
            if c<=0:
                raise ArithmeticError((j,k,c))
            if low is None or c<low:
                low=c
    return (low*10**6).__floor__()


if __name__=='__main__':
    for lab,f in [('q',q),('D',D),('h',h),('A-Gh+xH',A-G*h+x*H),
                ('quadratic majorant gap divided by 1+x',
                 F(9,4)-F(11,20)*(1+x)-(F(5,2)-x)*q)]:
        print(lab,positive(f),'millionths')
    print('cosine comparison quotient',positive(L,0,1,1),'millionths')
    print('PASS')

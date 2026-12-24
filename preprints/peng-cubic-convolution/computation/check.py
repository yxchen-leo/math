"""Run with Python 3 and SymPy. All assertions use polynomial identities or exact integers."""
import sympy as s
from collections import Counter
from random import Random

u,t,a,b,p,q = s.symbols('u t a b p q', real=True)
def dx(f):
    return s.diff(f,u)*a+s.diff(f,a)*p+s.diff(f,b)*q
def dt(f):
    return s.diff(f,t)+s.diff(f,u)*b+s.diff(f,a)*q-s.diff(f,b)*p
def check(f,g):
    assert s.expand(f-g)==0

W=b+s.I*a
D=u-3*t/2*s.conjugate(W)
Z=W**3*D
L=(u*(b*b-a*a/3)-t*b*(a*a+b*b))/2
P=(u-3*t*b/2)*p+3*t*a*q/2+a*a/2
Q=(u-3*t*b/2)*q-3*t*a*p/2+a*b/2
R=a*a+b*b
check(s.im(Z),6*a*L)
check(s.re(Z),u*(b**3-3*b*a*a)-3*t/2*(b**4-a**4))
check(dx(L), b*Q-a*P/3)
check(dt(L), -b*P-a*Q/3)
def numerator(d):
    return s.im(s.conjugate(Z)*d(Z))
check(dx(L)*numerator(dt)-dt(L)*numerator(dx),6*L*R**2*(P**2+Q**2))
check(numerator(dx).subs(t,0),3*u**2*R**2*(b*p-a*q))
check((Z*s.conjugate(Z)).subs(t,0),u**2*R**3)
i,j=s.symbols('i j')
check((j*(i+j)**2+(i+j)*j**2+i*(j+i)**2+(j+i)*i**2)/2,(i+j)*(i*i+i*j+j*j))
print("Polynomial identities verified.")

# Independent check by multiplication of Laurent polynomials.
def mul(f,g):
    r=Counter()
    for i,x in f.items():
        for j,y in g.items():
            r[i+j]+=x*y
    return r
def test(x):
    A=sum(x.values())
    E=sum(j**3*y**2 for j,y in x.items())
    C=sum((i+j)*(i**2+i*j+j**2)*x[i]*x[j]*x[i+j] for i in x for j in x)
    # epsilon=1. U, B, P are doubled Fourier polynomials. M, N represent
    # 2i*u_s and -2i*u_st, respectively. Hence M*N = 4*u_s*u_st.
    U=Counter({0:2*(1+A)})
    B,P,M,N=(Counter() for _ in range(4))
    for n,v in x.items():
        for e in (-1,1):
            U[e*n]=-v
            B[e*n]=n*v
            P[e*n]=n*n*v
            M[e*n]=e*n*v
            N[e*n]=e*n*n*v
    assert mul(U,mul(B,P))[0]-mul(U,mul(M,N))[0]==8*(1+A)*E-4*C
    assert C<=2*A*E

rng=Random(2921924)
test(Counter())
test(Counter({1:8,2:3,3:1}))
for n in range(1,41):
    for k in range(4):
        test(Counter({j:rng.randrange(0,100) for j in range(1,n+1) if rng.randrange(k+1)==0}))
print("Fourier coefficient checks passed on 162 integer sequences.")

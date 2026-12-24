"""Independent numerical comparisons for the beta and shifted-integral formulas.
Requires mpmath. The numerical checks are not used to prove independence.
"""
import mpmath as m
m.mp.dps=100
a=m.pi/3
p=m.pi
z=m.zeta
w=m.exp(1j*a)
b=m.im(m.polylog(8,w))
def moment(r,k):
    # x=f(theta), x=exp(-u). Exponential decay at infinity.
    def fun(u):
        x=m.exp(-u)
        v=2*m.asin(x/2)-a
        return v**r*(-u)**k*x/m.sqrt(1-x*x/4)
    return m.quad(fun,[0,1,3,7,15,40,100,250,500])
def alt(n):
    c=m.mpf(1)
    l=s=0
    for j in range(450):
        l+=c/(16**j*(2*j+1)**n)
        c*=m.mpf(2*(2*j+1))/(j+1)
        s+=1/(c*(j+1)**(n+1))
    return (-1)**(n-1)*m.factorial(n-1)*l,s
def check(name,e):
    print(name,m.nstr(e,10))
    assert abs(e)<m.mpf('1e-85')
L,S=alt(8)
W=moment(4,3)
for k,v in [('L8',L),('Cl8',b),('S9',S),('W',W)]:print(k,m.nstr(v,44))
check("L8 integral",L-moment(0,7))
check("S9 integral",S+128*(moment(1,7)+a*L)/m.factorial(7))
check("ordinary equality",9216*p*L/m.factorial(7)+216*S+13921*z(9)+1296*z(2)*z(7)
      +6087*z(3)*z(6)+4428*z(4)*z(5)+192*z(3)**3)
check("extra moment",L-35*W/16+2835*b/2+4753*p**5*z(3)/1296
      +1435*p**3*z(5)/36+735*p*z(7)/2)
l7,s8=alt(7)
g8=-s8+64*a*l7/m.factorial(6)
check("even weight eight",g8-33623*p**8/8164800+8*p**2*z(3)**2/9
      +3*moment(5,2)/20-32*z(3)*z(5))

# Independent single-integral representations of the two depth-two sums.
def dz53(t):
    return t**4*m.polylog(3,m.exp(-t))/m.expm1(t) if t else m.mpf(0)
def re71(t):
    x=w*m.exp(-t)
    return t**6*m.re(-x*m.log(1-x)/(1-x))
pts=[0,m.mpf('0.25'),1,4,10,30,80,200,400]
D=m.quad(dz53,pts)/m.factorial(4)
R=m.quad(re71,pts)/m.factorial(6)
for k,v in [('zeta53',D),('real71',R),('G8',g8)]:print(k,m.nstr(v,46))
check("cubic identity",270*R+7*D+125*z(3)*z(5)-799331*z(8)/5184)
check("seventh order",g8-14*D/15-38*z(3)*z(5)/3
      -2*z(2)*z(3)**2/3-140879*z(8)/2880)

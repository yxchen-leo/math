"""Independent check via direct cotangents and a short Hurwitz-zeta tail.

Requires python-flint.  The rational verification in constants.py is standalone.
"""
from flint import arb, ctx, fmpq
from constants import enclose

ctx.prec=448
K=4096
D=11
pi=arb.pi()
d=4*pi.log()/pi**2
for k in range(2,K+1):
    z=pi/(2*k)
    d+=(1/z-z.cot())/z * (arb(k*k)/(k*k-1)).log()

# The constant 1/3 term of I_k is summed exactly for all k>K.
d+=(arb(K+1)/K).log()/3
for r in range(2,D+1):
    b=sum(arb(2*j+2).zeta()/(4**j*(r-j)) for j in range(1,r))
    d+=2/pi**2*b*arb(2*r).zeta(K+1)
# Each omitted coefficient is <= 4/9, integrate x^(-2D-2) from K.
tail=4/(9*(1-arb(K)**(-2))*(2*D+1)*arb(K)**(2*D+1))
assert tail<arb('1e-83')
d+=arb(0,tail.upper())
s=(d-2*arb(2).log()/pi)/arb(2).sqrt()

def rational(x):
    return fmpq(x.numerator,x.denominator)

for name,x,(a,b) in zip(("ordinary","strict"),(d,s),enclose()):
    assert x.is_finite() and rational(a)<x<rational(b)
    print(f"{name} Arb enclosure lies inside the rational bounds")
    print(x.str(78))

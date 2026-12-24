"""Check the corrected tenth-order Gauss error bound at a rational example.
Python 3.10+ with no external packages. Run from this directory with -B.
The exact Taylor coefficient here is obtained independently by multiplying
the binomial, exponential and polynomial series.
"""
from fractions import Fraction as Q
from math import factorial
import verify_exact as iv

a,b,c=Q(3,4),Q(21,32),Q(5,16)
M=1-a*a-b*b
alpha=M/(c*c)
r=b-a-M/c
h=Q(1,2**20)
if (M,alpha)!=(Q(7,1024),Q(7,100)):raise ArithmeticError()
def coeff(n):
    b0,left=Q(1),Q(0)
    for i in range(n+1):
        left+=b0*(r**(n-i))/factorial(n-i)
        b0*=c*(alpha-i)/(i+1)
    return left
target=abs(coeff(10)+(a-b)*coeff(9)-a*b*coeff(8))
# An upward estimate for the old real-valued formula on [0,h].
# The individual factors of (1+ax)(1-bx) are bounded separately.
z=[0,a-b+M*h]+[M*c**(j-2)/(j-1) for j in range(2,11)]
e=[Q(1)]
for j in range(1,11): e.append(sum(z[k]*e[j-k] for k in range(1,j+1))/j)
bad=(1+a*h)*e[10]+(a-b)*e[9]+a*b*e[8]
box=tuple(map(iv.rational,[a,b,c]))
panel=iv.raw(0,iv.rational(h).h)
corrected=Q(iv.tenth(box,iv.rational(M),panel).h,iv.S)
print('Exact |p^(10)(0)|/10! =',target)
print('Original real formula on [0,2^-20] at most',bad)
print('Corrected program bound on the panel',corrected)
if not (bad<Q(11,10**8) and Q(448,10**9)<target<Q(449,10**9) and
        4*bad<target<=corrected):
    raise ArithmeticError('The regression did not separate the two bounds')
print('PASS. The old expression underestimates this coefficient by a factor over four.')

"""Check the full local formula in (y,r,t) coordinates, including cross terms.

The five functions of position below are arbitrary smooth coefficients.
The check uses exact symbolic formulas on a chart and does not require a
global collar or any numerical test point. Requires SymPy.
"""
from sympy import Function, Matrix, symbols, diff, cancel

y, r, t = symbols('y r t', real=True)
z = (y, r, t)
s = Function('s')(y, r, t)
L = Function('L', positive=True)(y, r, t)
a, b, d = [Function(n)(y, s) for n in ('a', 'b', 'd')]
h = Matrix([[a, b, 0], [b, d, 0], [0, 0, L**2]])
J = Matrix([[1, 0, 0], [s.diff(y), s.diff(r), s.diff(t)], [0, 0, 1]])
A = Matrix([[1, 0, 0], [-s.diff(y)/s.diff(r), 1/s.diff(r), -s.diff(t)/s.diff(r)],
            [0, 0, 1]])
assert A*J == Matrix.eye(3)
G = J.T*h*J
# The inverse in the original coordinates
Hi = Matrix([[d/(a*d-b*b), -b/(a*d-b*b), 0],
             [-b/(a*d-b*b), a/(a*d-b*b), 0], [0, 0, L**-2]])
Gi = A*Hi*A.T
assert (Hi*h-Matrix.eye(3)).applyfunc(cancel) == Matrix.zeros(3)
for i in range(2):
    for j in range(2):
        gamma = sum(Gi[2,k]*(diff(G[k,j],z[i])+diff(G[k,i],z[j])-diff(G[i,j],z[k]))
                    for k in range(3))/2
        assert cancel(gamma) == 0, (i, j)
# Inward coordinate r, so the side uses -dr.  Evaluate on r=0, where
# s=q, s_y=q_y and s_t=q_t.  Keeping s_r positive checks independence
# of the extension of the shift off the side.
K2 = (a + 2*b*s.diff(y) + d*s.diff(y)**2)/(a*d-b*b)
assert cancel(Gi[2,2] - 1/L**2) == 0
assert cancel(-Gi[2,1] - s.diff(t)/s.diff(r)/L**2) == 0
assert cancel(Gi[1,1] - (K2+s.diff(t)**2/L**2)/s.diff(r)**2) == 0
assert cancel(G.det() - (a*d-b*b)*s.diff(r)**2*L**2) == 0
# K and L positive, k is cot(theta).  Here the numerator retains its sign.
K, ell, u = symbols('K ell u', positive=True)
k = symbols('k', real=True)
numer = (K*ell*k)/(u*ell**2)
denom2 = (K**2+(K*ell*k)**2/ell**2)/(u**2*ell**2)
assert cancel(numer - K*k/(u*ell)) == 0
assert cancel(denom2 - (K/(u*ell))**2*(1+k**2)) == 0
print('PASS: metric determinant, four time Christoffel symbols, signed contact angle.')

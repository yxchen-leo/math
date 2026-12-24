"""Exact checks for the sharp rising-factorial lower bound."""
from pathlib import Path
import runpy

base = runpy.run_path(str(Path(__file__).with_name("coefficients.py")))
Poly, H, T, prod, factorial, comb = (base[x] for x in ("Poly", "H", "T", "prod", "factorial", "comb"))
nonneg, check = base["nonneg"], base["check"]


def term(k, a, d, i):
    n = k+d
    c = 2**i*(2//factorial(i))*prod(n-r for r in range(2*i))
    return (c*prod(a+2*r for r in range(i))*prod(a+2*r for r in range(2*i))
            * prod(a+r for r in range(2*i, 8))*prod(a+r for r in range(4*i, 8))
            * prod(a+k+r for r in range(-1, d))*prod(a+k+r for r in range(-1, d+2*i)))


def high():
    k = H+14

    def v(d, i):
        return term(k, T+3, d, i)

    def q(j):
        return sum((k+1)**2*v(0, i)*v(0, j-i) - k**2*v(-1, i)*v(1, j-i)
                   for i in range(j+1))

    a, b, c = map(q, range(3))
    z = (T+11)**2
    w = 3**36
    p = prod(3*T+7+3*i for i in range(9))**4*(T+k+2)**2
    f = (w*z*a.coeff(3,0)*(1+5*T+10*T**2+10*T**3+6*T**4)
         - 4*(2*k+1)*p.coeff(3,0))
    nonneg("square", f)
    nonneg("remainder 0", w*z*a-f-4*(2*k+1)*p)
    nonneg("remainder 1", w*z*b*60+2*f*k**4)
    nonneg("remainder 2", w*z*c*3600-f*k**8)


def small(k):
    def vector(n):
        def m(i):
            c = factorial(n)*2**i//(factorial(n-2*i)*factorial(i))
            a = T+3
            return (Poly(c)*prod(a+2*j for j in range(i))*prod(a+2*j for j in range(2*i))
                    * prod((a+2*i+j)*(a+4*i+j) for j in range(n-2*i)))
        return [m(i) for i in range(n//2+1)]

    def con(x,y,j):
        return sum((x[i]*y[j-i] for i in range(j+1)
                    if i<len(x) and j-i<len(y)), Poly(0))

    a,b,c = [vector(i) for i in range(k-1,k+2)]
    d = [3**(4*k)*((k+1)**2*con(b,b,j)-k*k*con(a,c,j)) for j in range(k+1)]
    if k == 2:
        check([x.get((0,0,0,0),0) for x in d]==
              [3**8*z for z in (17820+324*11**2, -648*30*11, 324*30**2)], "k=2")
    d[0] -= (2*k+1)*prod(3*T+7+3*i for i in range(k))**4
    if k == 2:
        d[0] += 5*70**4-3**8*57024
        d[1] += 3**8*213840
        d[2] -= 3**8*291600

    def rec(row,l,h):
        qs = [0]*(k+1)
        for j,f in enumerate(row):
            for i in range(j+1):
                c = f*2**(h*(k-j))*comb(j,i)*l**(j-i)*(l+1)**i
                for t in range(k-j+1):
                    qs[i+t] += c*comb(k-j,t)
        if min(qs)>=0:
            return h
        check(h<7, (k,l,h,qs))
        return max(rec(row,2*l+i,h+1) for i in (0,1))

    check(all(p.deg(3)<=4*k for p in d), "degree")
    print("small", k, "depth", max(rec([x.get((0,0,0,i),0) for x in d],0,0)
                                    for i in range(4*k+1)))


if __name__ == "__main__":
    check(70**4 > 3564*9**4, "shift")
    for k in range(2,14):
        small(k)
    high()
    print("PASS. The middle and highest rows use the original proof.")

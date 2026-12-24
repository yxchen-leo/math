"""Check the normalization independently using a Gaussian orthant integral.
Requires mpmath. Floating point agreement is not a proof of irrationality.
"""
import mpmath as mp

mp.mp.dps = 80
pi = mp.pi


def integral(t):
    def f(s):
        return mp.acos(mp.sin(s)/(1 + 2*mp.sin(s)))
    return mp.quad(f, [0, pi*t])/pi**2


def orthant(t):
    # Four centered normals, unit variances, common correlation rho.
    # See 证明.md. Pairing z and -z keeps the expression real for rho<0.
    rho = mp.sin(pi*t)
    h = mp.sqrt(abs(rho) / (2*(1-rho)))
    special = mp.erf if rho >= 0 else mp.erfi
    sign = mp.sign(rho)

    def fun(z):
        y = special(h*z)**2
        return (1 + 6*sign*y + y*y)*mp.exp(-z*z/2)
    return mp.quad(fun, [0, 1, 3, 6, 10, 16, 24, 40, 70, 120])/(8*mp.sqrt(2*pi))


def main():
    print("mpmath", mp.__version__, "digits", mp.mp.dps)
    for n, d in [(0, 1), (1, 12), (-1, 12), (1, 40), (-1, 40), (99, 1000), (-99, 1000)]:
        t = mp.mpf(n) / d
        i = integral(t)
        p = orthant(t)
        # p = 24 * (fraction occupied by one orthoscheme)
        correct = mp.mpf(1)/16 + (3*(t-i))/2
        doubled = mp.mpf(1)/16 + 3*(t-i)
        residual = abs(p-correct)
        print(str(n)+"/"+str(d), "I =", mp.nstr(i, 28),
              "P =", mp.nstr(p, 22),
              "error =", mp.nstr(residual, 4),
              "doubled-factor error =", mp.nstr(abs(p-doubled), 6))
        if residual >= mp.mpf("1e-63"):
            raise ArithmeticError("normalization mismatch")
    # For t = 1/12, sending the 48th root of unity to its 7th power
    # replaces cos(7*pi/24) by cos(pi/24) in the Gram matrix.
    det = lambda c: mp.mpf(1)/2-3*c*c/4
    print("determinants", mp.nstr(det(mp.cos(7*pi/24)), 21), mp.nstr(det(mp.cos(pi/24)), 21))


if __name__ == "__main__":
    main()

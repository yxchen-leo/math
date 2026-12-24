"""Exact estimates for the part of the proof with 170 <= dimension < 1024."""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

SCALE = 10**18


def speed(d):
    n = 2*d
    # The first n sites have quadratic neighborhood growth.
    # At and after n use just the neighborhood of any n-element subset.
    k = 4*n
    v = -(-SCALE//k)
    for k in range(k-1, 0, -1):
        j = min(k,n)
        b = n*j+1-(j-1)*j//2-k
        assert b>0
        v = -(-(SCALE+b*v)//(b+k))
    return F(SCALE,v)


def log_lb(q):
    r = 0
    while q>=2:
        r += 1
        q /= 2
    assert 1<=q<2
    def series(x):
        return 2*sum(x**k/k for k in range(1,19,2))
    return r*series(F(1,3))+series((q-1)/(q+1))


def check():
    w = speed(169)
    least = None
    for d in range(170,1024):
        u = speed(d)
        n = 2*d
        q = F(d,3)
        B = q+1/q+n-2
        W = q-1+B
        lam = W-F(3,2)
        assert lam+2>n
        assert n+B>=F(3,2)*(lam+2)
        margin = (u+w)*log_lb(q)-lam
        assert margin>F(3,100)
        least = min((margin,d),least) if least is not None else (margin,d)
        w = u
    gap,d = least
    print("dimensions 170..1023, all 854 tests passed")
    print("minimum surplus at d =",d,">=",F((gap*10**7)//1,10**7))


if __name__=="__main__":
    check()

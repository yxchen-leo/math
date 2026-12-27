"""Check every comparison from dimension 31 through 169.
Optional — supply the compiled two_layers executable to recompute all coefficients.
With --independent, also use a pure Python implementation for dimensions 30 and 31.
"""
from fractions import Fraction as F
from pathlib import Path
from subprocess import check_output
import sys
from high_bounds import log_lb

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

S = 10**13
TABLE = {
    30: 626716123595, 31: 610526238532, 32: 595242384587, 33: 581349910351,
    34: 567647779995, 36: 542273219337, 38: 524136779109, 40: 503009334493,
    42: 483676545007, 45: 457561668700, 48: 434373561448, 52: 413218514235,
    55: 394873033876, 59: 373006139441, 64: 349145541931, 70: 324581992246,
    77: 300291118416, 85: 276962738288, 95: 252819828453, 107: 229263431360,
    122: 205756958539, 140: 183623520173, 163: 161853504388,
}


def speed(d):
    return max(F(S,time) for e,time in TABLE.items() if e<=d)


def compare():
    margins = []
    for d in range(31,170):
        n = 2*d
        q = F(50 + 50*min(d,50) + 45*max(0,d-50),100)
        B = n-2+q+1/q
        lam = q-1+B-F(3,2)
        assert lam+2>n and n+B>=F(3,2)*(lam+2)
        surplus = (speed(d)+speed(d-1))*log_lb(q)-lam
        assert surplus>0
        margins.append((surplus,d))
    gap,d = min(margins)
    print("139 comparisons passed, least surplus at dimension",d,">=",F((gap*10**7)//1,10**7))


def independent(d):
    """Arbitrary-precision implementation with explicit terminal extensions."""
    n = 2*d
    K = (6 if d<38 else 4 if d<51 else 3)*d
    L = (8 if d<33 else 6 if d<38 else 4 if d<51 else 3)*d*d
    def start(k):
        h = min(k,n)
        return n*h+1-h*(h-1)//2
    edge = [0] + [i*(i.bit_length()+1) - 2**i.bit_length() for i in range(1,L+1)]
    b = [0]*K
    for _ in range(4 if d<51 else 3):
        for k in range(K,0,-1):
            m = min(k-1,n)
            expected = k*b[k-1]
            if m:
                expected -= (b[k-1]-b[k-1-m])*min(k*m,edge[k])//m
            if k == K:
                f = [None]*start(k)+[-(-(S+expected)//k)]*(L+n+1-start(k))
                continue
            t = [None]*start(k)
            for l in range(start(k),L+1):
                a,z = max(l,start(k+1)), l+n
                g = min((l-k)*(z-a),max(0,edge[l]-n*k))
                rise = -((f[z]-f[a])*g//(z-a))
                t.append(-(-(S+expected+rise+(l-k)*f[z])//l))
            t.extend([t[-1]]*n)
            f = t.copy()
            step = 0
            for i in range(L-1,start(k)-1,-1):
                step = max(step,t[i]-t[i+1])
                f[i] = f[i+1]+step
                assert f[i] >= t[i] and f[i]-f[i+1] >= f[i+1]-f[i+2] >= 0
        top = f[n+1:n+1+K]
        a = max(x-y for x,y in zip(top,b))
        b = [v-top[0] for v in top]
    return a


if __name__ == "__main__":
    args = sys.argv[1:]
    programs = [arg for arg in args if arg!='--independent']
    if programs:
        assert len(programs)==1
        lines = check_output([str(Path(programs[0]).resolve())],text=True).splitlines()
        assert len(lines)==len(TABLE)
        assert dict(tuple(map(int,s.split())) for s in lines)==TABLE
        print("C99 recurrence verified for all",len(TABLE),"dimensions")
    else:
        print("Using tabulated coefficients. To recompute them, supply the compiled C99 program.")
    compare()
    if '--independent' in args:
        for d in (30,31):
            assert independent(d)==TABLE[d]
            print("Python replication passed for dimension",d)

"""Exact upper sums used in A269304稀疏例外判据.md. Standard Python only."""
from math import factorial
def bound(M=300,S=10**10,b=51):
    assert M%300==0
    a=M//6
    hi=b*M//100
    W=[(i,(S+i-1)//i) for i in range(a,hi+1)]
    f=[1]
    num=0; den=24*S**4
    for k in range(2,6):
        # Keep only sums of lower endpoints <= M-a.
        g=[0]*(M-a+1)
        for i,wi in W:
            for j,wj in enumerate(f[:M-a+1-i]):
                if wj: g[i+j]+=wi*wj
        f=g
        val=sum(f[M-hi-(k-1):])*(24//factorial(k-1))*S**(5-k)
        print('k',k, 'upper in units of 1/1000000:',(val*10**6+den-1)//den)
        num+=val
    print("Total in units of 1/10000, rounded up:", (num*10000+den-1)//den)
    return num,den
if __name__=='__main__':
    num,den=bound()
    assert num*1000 < 602*den
    # The near-equal pair costs at most 2*(1/20)*(1/2)=0.05.
    assert num*1000 + 50*den < 652*den
    # Lower bound for integral int_.001^.49 t^(-1/4)/(1-t) dt.
    # After t=s^4 use s=.18 .. .836, both strictly inside the limits.
    from fractions import Fraction as F
    lo,hi=F(18,100),F(836,1000)
    assert lo**4>F(1,1000) and hi**4<F(49,100)
    mass=sum(4*(hi**(3+4*j)-lo**(3+4*j))/(3+4*j) for j in range(10))
    assert mass>F(101,100)
    print("Lower integral in units of 1/1000000, rounded down:",int(mass*10**6))
    # For level X^.4999, log(6*.4999 - 1) > 2 * (x - 1)/(x + 1).
    lev=F(4999,10000)
    z=6*lev-1
    assert 2*(z-1)/(z+1)>F(665,1000)>F(652,1000)
    print("Margins checked.")

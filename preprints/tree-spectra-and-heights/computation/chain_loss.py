"""Numerical experiment for equal-length caterpillars. No external libraries.

The shooting method is independent of the Newton solver in tree_loss.py.
All printed large-N diagnostics are floating point, not rigorous bounds.
"""
from math import exp, fsum, log, log1p, pi, sqrt, tan
from tree_loss import W_price, binary_log

LOG2=log(2.0)


def W_eN(N):
    # Positive solution of z+log(z)=1+log(N/sqrt(2)).
    z=target=1+log(N/sqrt(2))
    for _ in range(12):
        z-=(z+log(z)-target)*z/(z+1)
    return z


def entropy(t):
    if t<=0 or t>=1:
        return 0.0
    return -t*log(t)-(1-t)*log1p(-t)


def cost(r):
    # Natural-log entropy deficit at 1/2+r, evaluated without subtracting log(2).
    t=2*r
    if abs(t)<0.04:
        x=t*t
        return x*(0.5+x*(1/12+x*(1/30+x*(1/56+x*(1/90+x/132)))))
    if abs(t)>=1:
        return LOG2
    return ((1+t)*log1p(t)+(1-t)*log1p(-t))/2


def shoot(weights):
    # Start with q0. Track q-1/2 for accuracy, keeping the odds of each side mass.
    if len(weights)<2 or any(a<=0 for a in weights):
        raise ValueError("Expected positive corridor lengths")
    def trace(x,output=False):
        y=x
        odds=1.0
        if output:
            gains=[]
            penalties=[]
        for j,w in enumerate(weights):
            if not -0.5<y<0.5:
                return 1 if y>0 else -1
            if output:
                penalties.append(w*cost(y))
            r=(0.5+y)/(0.5-y)
            if j==len(weights)-1:
                if output:
                    return fsum(gains)-fsum(penalties),gains,penalties
                if not odds:
                    return -1
                return log(odds)+w*(log1p(2*y)-log1p(-2*y))
            if w==1:
                odds*=r
            else:
                s=w*(log1p(2*y)-log1p(-2*y))
                if s>690:
                    return 1
                odds*=exp(s)
            p=odds/(1+odds)
            if output:
                gains.append(entropy(p))
            y+=p
        raise ArithmeticError("No endpoint")
    lo,hi=-0.5,0.0
    for _ in range(85):
        x=(lo+hi)/2
        if x==lo or x==hi:
            break
        if trace(x)>0:
            hi=x
        else:
            lo=x
    result=trace(lo,True)
    if not isinstance(result,tuple):
        raise ArithmeticError("Shooting lost the feasible endpoint")
    return result[0]


def centered(N,k):
    g=N-k
    return (1+2*(g//2),)+(1,)*(k-1)+(1+2*(g-g//2),)


def continuous_energy(N,k):
    # theta, y, mu solve the two continuous endpoint equations.
    lo,hi=0,pi/2
    for _ in range(80):
        theta=(lo+hi)/2
        y=theta*tan(theta)/k
        mu=2*(theta/k)**2
        if -log(2*y*y+mu)>(4*(N-k)+2)*y:
            lo=theta
        else:
            hi=theta
    # The extra 2 in the derivative comes from the trapezoidal endpoints.
    return (4*(N-k)+2)*y*y+4*y-k*mu


def checks():
    from itertools import product
    tested=0
    for k in range(1,6):
        for ends in ((0,0),(1,2),(4,2),(5,5)):
            w=[1+2*ends[0]]+[1]*(k-1)+[1+2*ends[1]]
            if k>1 and ends==(1,2):
                w[1]=3
            # Cut coordinates in the Newton solver are oriented away from leaf 0.
            # Here leaf 0 is the right endpoint, leaf 1 is the left endpoint.
            es=[((i,),1) for i in range(2,k+2)]
            es+=[(tuple(range(1,i+2)),v) for i,v in enumerate(w)]
            L=k+sum(w)
            a,b,_=W_price(k+2,tuple(sorted(es)),L)
            lo=(k-L+binary_log(a)[0])*LOG2
            hi=(k-L+binary_log(b)[1])*LOG2
            val=shoot(w)
            assert float(lo)-1e-11<=val<=float(hi)+1e-11
            tested+=1
    print("PASS independent shooting vs rational tangents on",tested,"compressed paths")
    count=0
    for N in range(1,11):
        best=1.0
        for marks in product((0,1),repeat=N):
            if not sum(marks):
                continue
            w=[1]
            for flag in marks:
                if flag:
                    w.append(1)
                else:
                    w[-1]+=2
            value=shoot(tuple(w))/(sum(marks)*LOG2)
            best=min(value,best)
            count+=1
        target=min(shoot(centered(N,k))/(k*LOG2) for k in range(1,N+1))
        assert abs(best-target)<1e-10
    print("PASS",count,"nonempty path markings through 10 internal vertices (numerical only)")


def convergence(powers):
    print("Numerical only: centered block from asymptotic minimization, not a proof of optimality")
    print("N k k/N z N^2*E/k-4*z^2 difference_from_-2pi^2 N^2*(E-E_cont)/k")
    for j in powers:
        N=2**j
        z=W_eN(N)
        k=min(N,max(1,round(N*(z+1)/(2*z))))
        E=shoot(centered(N,k))
        remainder=N*N*E/k-4*z*z
        cont_error=N*N*(E-continuous_energy(N,k))/k
        print(f"{N} {k} {k/N:.8f} {z:.8f} {remainder:.8f} {remainder+2*pi*pi:.8f} {cont_error:.8f}")


if __name__=="__main__":
    import sys
    checks()
    convergence(range(4,int(sys.argv[1])+1 if len(sys.argv)>1 else 19,2))

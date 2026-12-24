"""Exact rational checks for the two thresholds on the original weight."""
from RoughConstants import Q, dickman_hi, triangular, precise_euler

G = Q(5615,10000)
a = Q(249,1000)

def combine(n, u, v, d, e):
    return (d[n]*v+(u+d[0])*e[n]
            +sum((d[j]+d[j-1])*e[n-j] for j in range(1,n+1)))

def error(rho, t, t0, s0, two, one, bound):
    start, step, N = Q(9,4), Q(1,4), 64
    s, u1 = 4*start+N*step, 2*start+N*step
    assert 1/a < t < t0 and s==25 and u1==Q(41,2)
    assert s/t <= two and u1/t+s0/t0 <= two and s0/t0 < one
    assert 2*a+two<1
    assert 0 < two < Q(251,1000)
    if two <= Q(1,5):
        assert 6*a+Q(5,2)*two < 2
    if one > Q(1,250):
        assert one <= Q(257,6000) and 6*(a+s0/t0)+a<2
    else:
        assert 4*a+s0/t0<1 and 14*a+12*s0/t0<4 and 38*a+20*s0/t0<10
    D = [rho(start+i*step-1)/(Q(5614,10000)*(start+i*step))
         for i in range(N+1)]
    u = 1+2*D[0]
    e = [combine(i,u,u,D,D) for i in range(N+1)]
    e4 = combine(N,u*u,u*u,e,e)
    e0, v, _ = triangular(rho,s0,Q(4),Q(1,4))
    err4 = G**2*a**2*t**4*e4
    err2 = G**2*a**2*(t*t0)**2*(e[N]*v*v+e0*u*u+e[N]*e0)
    print('t,t0', t,t0, 'degrees',s/t, u1/t+s0/t0, s0/t0)
    print('4-color, 2-sided, mixed, total', *map(float,(e4,err4,err2,err4+2*err2)))
    assert e4 < Q(805,10**15)
    assert err4+2*err2 < bound < Q(1,200000)
    return err4 + 2*err2

def check():
    assert Q(5614,10000)<precise_euler()[0]<precise_euler()[1]<G
    rho = dickman_hi()
    error(rho,125,5000,Q(79,4),Q(1,5),Q(1,250),Q(43,10**7))
    error(rho,100,5000,Q(79,4),Q(1,4),Q(1,250),Q(185,10**8))
    error(rho,100,432,Q(37,2),Q(1,4),Q(257,6000),Q(175,10**8))
    for t,s,one,bound in [(6000,Q(95,4),Q(1,250),Q(108,10**12)),
                          (500,Q(85,4),Q(257,6000),Q(62,10**12)),
                          (400,Q(17),Q(257,6000),Q(863,10**7))]:
        e,u,_ = triangular(rho,s,Q(4),Q(1,4))
        cost=G**2*a**2*t**4*(2*u*u*e+e*e)
        print('one-threshold t',t,'level',s/t,'cost',float(cost))
        assert s/t<one and 2*s/t<=Q(1,5) and cost<bound

if __name__=='__main__':
    check()

"""Numerical checks only. Requires mpmath. Run with python check.py."""
import mpmath as mp

mp.mp.dps = 60
pi = mp.pi
one = mp.mpf(1)


def interpolate(L, a):
    r = L // 2
    b = (a - 1) / (a + 1)
    answer = 0
    weights = [one / (L + a)]
    nodes = []
    for j in range(1, r + 1):
        start = pi * (j - mp.mpf("0.5")) / r
        th = mp.findroot(lambda x: r * (x - start) - mp.atan(mp.cot(x / 2) / a),
                         (start, pi * j / r))
        assert start < th < pi * j / r
        u = mp.cos(th)
        nodes.append(th)
        Q = lambda x: (1+b) * mp.cos(r*x) + (1-b) * mp.cot(x/2) * mp.sin(r*x)
        assert abs(Q(th)) < mp.mpf("1e-50")
        q1 = -mp.diff(Q, th) / mp.sin(th)
        q2 = (mp.diff(Q, th, 2) + u*q1) / mp.sin(th)**2
        ell = (L + 1 - (L - 1) * b) / ((1 - u) * q1)
        h = (1 - th/pi) / 2
        answer += ell**2 * ((1 - (1-u)*q2/q1)*h + (1-u)/(2*pi*mp.sin(th)))
        weights.append(2 / (L + (1 - b*b)/(1 - 2*b*u + b*b)))
    return answer - one/2, weights, nodes


def verify(L):
    a = mp.findroot(lambda x: interpolate(L, x)[0], ("0.4", "0.8"))
    residual, w, theta = interpolate(L, a)
    assert 0 < a < 1 and abs(residual) < mp.mpf("1e-44")
    assert min(w) > 0 and abs(sum(w)-1) < mp.mpf("1e-46")
    for k in range(1, L):
        assert abs(w[0]+mp.fsum(p*mp.cos(k*t) for p, t in zip(w[1:],theta))) < mp.mpf("1e-46")
    M = w[0]/2 + mp.fsum(p*(1-t/pi)/2 for p,t in zip(w[1:], theta))
    b = (a-1)/(a+1)

    def integrand(y):
        if y == 0:
            return L/(L+a)
        t = mp.exp(-y/L)
        e = mp.exp(-y)
        A = e*(t-b)/(1-b*t)
        B = e*(t+b)/(1+b*t)
        return y*(A/(1-A) + B/(1+B))

    M2 = one/4 + mp.quad(integrand, [0, 1, 4, 16, mp.inf]) / (pi*L)**2
    assert abs(M - M2) < mp.mpf("1e-44")
    predicted = one/4 + one/(4*L**2) - mp.sqrt(2)/(3*L**3) + 3*one/(4*L**4)
    print(L, *[mp.nstr(v, 16) for v in (a, b, M, (a - 1/mp.sqrt(2) + 3*one/(4*L))*L**2,
                                        (M-predicted)*L**5)])


if __name__ == "__main__":
    print("L a b M L^2*(a-a_approx) L^5*(M-M_approx)")
    for n in (2, 4, 6, 8, 16, 32, 64, 128):
        verify(n)
    print("PASS (numerical checks only)")

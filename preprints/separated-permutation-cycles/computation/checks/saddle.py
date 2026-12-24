"""Numerical checks on the asymptotic in the research note. Python 3.10+.

All entries labelled asymptotic use floats and serve only as diagnostics.
The matching computation uses positive terms and ratios. No special functions
outside the standard library are required.
"""
from math import exp, log, pi, sqrt, erfc, fsum, lgamma
import csv
from pathlib import Path
from regular import counts

GAMMA_E = 0.57721566490153286061


def F(h):
    return (sqrt(pi)/2) * exp(h*h) * erfc(-h)


def J(h):
    # J(0) = gamma_E/2 and J'(h) = 2 F(h).
    # Terms of degrees k and k+2 are related by the gamma recurrence.
    vals = [GAMMA_E/2]
    for k, term in [(1, sqrt(pi)*h), (2, h*h)]:
        for _ in range(5000):
            vals.append(term)
            term *= 2*k*h*h / ((k+1)*(k+2))
            k += 2
            if abs(term) < 1e-18 and k > 4*h*h:
                break
        else:
            raise OverflowError("series too long")
    return fsum(vals)


def saddle(m, theta=1.0):
    if m <= 0 or theta <= 0:
        raise ValueError("m and theta must be positive")
    a = sqrt(m)/theta
    if a < 0.15:
        raise ValueError("theta too large for this double precision example")
    lo, hi = -4., sqrt(log(2+a)) + 1.
    for _ in range(70):
        mid = (lo+hi)/2
        if F(mid) < a:
            lo = mid
        else:
            hi = mid
    return (lo+hi)/2


def log_prob(m, wedges, triangles, theta=1.):
    b = sqrt(m)
    h = saddle(m, theta)
    v = h*b + theta/2
    return (lgamma(theta)+(1-theta)*log(b) + theta*J(h) - 2*h*b
            - log(2*pi*v)/2 - (0.5+triangles/m)*h*h + (wedges-triangles)/(2*m))


def path_stats(n, d):
    k = min(n-1, d-1)
    m = k*n - k*(k+1)//2
    deg = (min(i, k) + min(n-1-i, k) for i in range(n))
    w = sum(a*(a-1)//2 for a in deg)
    t = sum((n-i)*(i-1) for i in range(2, k+1))
    return m, w, t


def matching_logs(stop):
    # U = 1 - p_2 for PD(1). By deleting the first size-biased color,
    # U = 2V(1-V)+(1-V)^2 U', with V uniform and U' an independent copy.
    # The integral for m edges is E U^m. The recurrence is exact.
    # Evaluate scaled by the previous value to avoid underflow of E U^m.
    logs = [0.]
    for m in range(1, stop+1):
        terms = []
        log_w = 0.
        prev = logs[-1]
        for j in range(1, m+1):
            log_w += log(2*(m-j+1)/(2*m-j+1))
            term = exp(log_w + (logs[m-j] - prev))
            terms.append(term)
            # U in [0,1] gives E U^k <= (E U^(m-1))^(k/(m-1)).
            # Combining this with decreasing w bounds the entire tail.
            if j < m and log_w - prev*(j-1)/(m-1) < -46:
                if log(2*(m-j)/(2*m-j)) - prev/(m-1) <= 0:
                    break
        logs.append(prev + log(fsum(terms)/(2*m)))
    return logs


def main(save=False, large=False):
    rows = []
    def put(graph, n, m, w, t, value, theta=1.):
        predicted = log_prob(m, w, t, theta)
        ratio = exp(value-predicted)
        rows.append((graph, n, m, w, t, theta, value, predicted, ratio))
        print(f"{graph:11}  n={n:7d}   theta={theta:.1f}   log(P)={value:13.7f}    P/estimate={ratio:.8f}", flush=True)
    for d, size in [(2, 40), (3, 30), (4, 24)]:
        for theta in (1, 2):
            a = counts(size, d, theta)
            for n in (10, 20, size):
                log_exact = log(a[n]) + lgamma(theta) - lgamma(n+theta)
                put("path_d"+str(d), n, *path_stats(n, d), log_exact, theta)
    steps = [1, 10, 50, 100, 200, 500, 1000, 2000, 5000, 10000]
    if large:
        steps += [20000, 50000, 100000]
    matches = matching_logs(steps[-1])
    if abs(matches[1] + log(2)) > 1e-13 or abs(exp(matches[2])-7/24) > 1e-13:
        raise ArithmeticError("small matching check failed")
    for m in steps:
        put("matching", 2*m, m, 0, 0, matches[m])
    if save:
        with Path(__file__).with_name("numeric.csv").open("w", encoding="utf8", newline="") as f:
            w = csv.writer(f, lineterminator="\n")
            w.writerow(["graph", "n", "m", "wedges", "triangles", "theta",
                        "log_probability_numeric", "log_asymptotic", "ratio"])
            w.writerows(rows)


if __name__ == "__main__":
    import sys
    main("--save" in sys.argv, "--large" in sys.argv)

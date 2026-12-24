"""Rational checks for the separation, the two crossing cases, and the chosen indices."""
from fractions import Fraction as Q
from itertools import product
from argparse import ArgumentParser
from pathlib import Path
import json

a0 = Q(1, 4)
lo, hi = Q('0.24999'), Q('0.25001')
tol, sigma, tau = Q('0.0001'), Q('0.00000001'), Q('0.000001')
m, p = 1-tol, 1+tol
q0, q1 = 1-tau, a0*(1+tau)


def positive_margins():
    checks = {
        "lower separation": q1*(1-sigma)/(1+sigma)-a0,
        "upper separation": 1-q0*(1+sigma)/(1-sigma),
        "lower displacement": Q('.05')*lo-Q('.012'),
        "lower comparison": m*lo**2-Q('.05'),
        "upper displacement": Q('.063')-p*hi**2,
        "upper ratio": Q('3.981')-Q('.995')/lo,
        "direct first": m*Q('.995')+Q('.012')-p,
        "direct second": m-p*a0*Q('3.6')-Q('.063'),
        "shifted ratio lower": Q('3.6')*(lo/hi)**4-Q('3.59'),
        "shifted ratio upper": Q('3.983')-Q('3.981')*(hi/lo)**4,
        "shifted displacement": Q('.00025')-Q('.063')*hi**4,
        "shifted first": m*Q('3.59')-p,
        "shifted second": m-p*a0*Q('3.983')-Q('.00025'),
    }
    assert all(value > 0 for value in checks.values()), checks
    return {k: str(v) for k, v in checks.items()}


def compare(a, b, c, d, f):
    n = 0
    while d <= Q('.05') * a**(n+1):
        n += 1
    j = 0
    while c*b**(j+1) >= Q('.995')*a**n:
        j += 1
    assert n >= 10 and j >= 10
    if f > p*a**(n+2):
        # Need only make the comparison term small enough at the first endpoint.
        j2 = j
        while m*a**(n+2)-d <= p*c*b**j2:
            j2 += 1
        assert m*a**(n+2)-p*c*b**j2-d > 0
        assert p*a**(n+2)-m*a0*c*b**j2-f < 0
        return 'comparison'
    if c*b**j > Q('3.6')*a**n:
        n, j, mode = n-4, j-4, 'shifted'
    else:
        mode = 'direct'
    assert p*a**n-m*c*b**j-d < 0
    assert m*a**n-p*a0*c*b**j-f > 0
    return mode


def run():
    margins = positive_margins()
    counts = dict(comparison=0, direct=0, shifted=0)
    for a,b,c in product((lo, a0, hi), (lo, a0, hi), (1, 4)):
        for n in (14, 29, 68, 137):
            for f in (a0**278, a0**n, a0**(n+2)):
                for d in (Q('.02')*a**n, Q('.05')*a**n, Q('.012')*a**n):
                    counts[compare(a,b,c,d,f)] += 1
    assert min(counts.values()) > 0
    return dict(strict_positive_margins=margins, trial_counts=counts)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O.")
    parser = ArgumentParser()
    parser.add_argument("--save", action="store_true")
    args = parser.parse_args()
    result = run()
    print(len(result["strict_positive_margins"]), "strict bounds.", result["trial_counts"])
    if args.save:
        Path(__file__).with_suffix(".json").write_text(json.dumps(result, indent=2)+'\n',
                                                     encoding="utf-8")

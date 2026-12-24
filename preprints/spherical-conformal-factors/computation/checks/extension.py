"""Additional checks for the classification in ../paper/ (Python 3.9+).

These are not needed for the negative answer in ../record/. Only the
standard library and the adjacent public verifier are used.
"""
from fractions import Fraction as frac
from pathlib import Path
import argparse
import runpy

v = runpy.run_path(str(Path(__file__).resolve().parents[1] / "record" / "verify.py"))


def coefficients(k):
    b = lambda i: frac(i, 2) - 3
    theta = 2 + frac(1, k)
    assert 4*k+2 == 2*k*theta
    assert 4*k+6-2*theta*(k+1) == -frac(2, k)
    # Scalar parameter beta=1 in the change of target coordinate.
    s, t = -frac(1, k), -frac(k-1, k*k)
    assert k*s+1 == 0
    assert k*t+(k+1)*s+2 == 0
    assert (k+1)*t+1 == frac(1, k*k)
    assert (k+2)*s+2 == frac(k-2, k)
    return b(k)*(k+1)*(4*k+10)/(k*(4*k+6)) - b(k+1)


def check_jacobian(eliminate):
    P = v['harmonic'](20, 0)
    G = [v['derivative'](P, i) for i in range(3)]
    J = (v['product'](g, {m: 1}) for g in G for m in v['basis'](36))
    r, minor = eliminate(J, {m: i for i, m in enumerate(v['basis'](55))})
    if r != 1596 or minor == 0:
        raise ArithmeticError((r, minor))
    print(f"J55 rows 1596 columns 2109 rank {r} minor {minor} (mod 127)")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--plain", action="store_true")
    args = parser.parse_args()
    a = coefficients(20)
    if a != frac(33, 172):
        raise ArithmeticError(a)
    print("Cubic-field coefficient:", a)
    check_jacobian(v["plain" if args.plain else "packed"])

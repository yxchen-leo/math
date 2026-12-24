"""Compare exact recurrences for both the symmetric and alternating groups.

Run with Python 3.10+ without -O or -OO. The two symmetric counts are
computed independently, as are the two alternating counts. The alternating
checks in this file use the two rounding procedures from the companion files.
No network or third-party packages are needed.
"""
from itertools import accumulate
from math import isqrt
from pathlib import Path
import json

import verify_orders as first
import independent_check as second


def delete_two_factor(s):
    """Divide the symmetric series by the row at 2, then charge two extra points."""
    odd = []
    for n, x in enumerate(s):
        power = 2
        while power <= n:
            x -= odd[n-power]
            power *= 2
        assert x >= 1
        odd.append(x)
    return [x + (s[n-2] - odd[n-2] if n >= 2 else 0)
            for n, x in enumerate(odd)]


def alternating_direct(N):
    """Use decreasing degrees and increasing odd primes, then prefix-sum."""
    exact = [1] + [0]*N
    q = 2
    while q+2 <= N:
        exact[q+2] = 1
        q *= 2
    for p in range(3, N+1, 2):
        if any(p % d == 0 for d in range(3, isqrt(p)+1, 2)):
            continue
        powers = []
        q = p
        while q <= N:
            powers.append(q)
            q *= p
        for j in range(N, p-1, -1):
            x = exact[j]
            for q in powers:
                if j < q:
                    break
                x += exact[j-q]
            exact[j] = x
    return list(accumulate(exact))


def compare():
    if not __debug__:
        raise SystemExit("Run Python without -O or -OO")
    nmax = first.LIMIT
    assert nmax == second.TOP == 25_000
    x = first.coefficients(nmax)
    assert first.verify(x) == json.loads(Path(__file__).with_name("orders.json").read_bytes())
    y = second.verify()
    assert x == y
    a = delete_two_factor(x)
    b = alternating_direct(nmax)
    assert a == b and len(a) == nmax+1
    assert a[87] == 9074 and a[81] == 6588
    for i in range(1, nmax+1):
        lower, upper = first.log_bounds(a[i])
        key = 97_705 if i == 87 else 97_702 if i == 81 else 97_697
        assert 0 <= lower <= upper
        assert (upper*100_000)**2 < i*(key*first.SCALE)**2
        assert b[i]*second.ONE < second.exp_range(key, i)[0]
        if i in (81, 87):
            lo = 97_702 if i == 87 else 97_697
            assert (lower*100_000)**2 > i*(lo*first.SCALE)**2
            assert b[i]*second.ONE > second.exp_range(lo, i)[1]
    summary = dict(entries_per_group=nmax+1,
                   symmetric=first.digest(x), alternating=first.digest(a),
                   alternating_samples={str(i): a[i] for i in [0, 1, 2, 3, 10, 57, 81, 87,
                                                                    1000, 5184, nmax]},
                   alternating_thresholds=[97_697, 97_702, 97_705], denominator=100_000)
    path = Path(__file__).with_name('both.json')
    if path.exists():
        assert json.loads(path.read_bytes()) == summary
    return x, a, summary


if __name__ == "__main__":
    print(json.dumps(compare()[-1], indent=2))

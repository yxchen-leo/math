"""Reproduce the A335898 construction with integer arithmetic only.

The proof is A335898.lean. This program supplies examples and cross-checks.
Band evaluation uses the reset observation of @PythonProgrammer77.
Run without -O so the internal checks are enabled.
"""
from functools import cache
from hashlib import sha256
from pathlib import Path
import argparse
import json
import sys

if not __debug__:
    raise RuntimeError("Run this verifier without -O.")


def v(i):
    return 1 << (i + 2)


@cache
def R(i):
    return 28 if not i else v(i) * (R(i - 1) + 1)


def W(i):
    return 6 if not i else R(i - 1)


@cache
def high(i, m):
    """Return whether a(m) is v(i)+1 inside its initial two-valued band."""
    assert R(i) <= m <= R(i) + W(i)
    if i == 0:
        return (m - 28) % 3 != 0
    # At m=R(i) the two child bits before m are both zero. Of any
    # three preceding full parent blocks, one resets these bits to 00.
    # States 0,1,2 represent 00,01,10 respectively. An active gate
    # cycles through them. An inactive gate shifts a zero into the pair.
    h = v(i)
    last = (m - 1) // h
    start = max(R(i - 1) + 1, last - 3)
    state = 0
    for q in range(start, last + 1):
        length = min(m - q * h, h)
        if high(i - 1, q):
            state = (state + length) % 3
        else:
            state = 2 if length == 1 and state == 1 else 0
    return state != 0


def strip(i, d, start, stop):
    return all(high(i, q) for q in range(start // d, (stop - 1) // d + 1))


def joint(i, b, z):
    return all(strip(i, d, z, z + 2 * b) for d in (8 * b, 8 * b + 1))


def window(k, choice="first", trace=False):
    """Find z with a rise in every block of 4 in [z,z+2^(k-2))."""
    assert k >= 5
    end = k - 3
    b = 1 << end
    i = 1
    while R(i) + 1 < 14 * b:
        i += 1
    assert i <= end and R(i - 1) + 1 < 14 * b
    u = (8 * b + 1) * (R(i) + 1)
    z = next(p for p in (u + b, u + 11 * b) if joint(i, b, p))
    blocks = 1
    while True:
        assert (8*b + 1)*(R(i) + 1) + b <= z
        assert z + 3*b <= (8*b + 2)*(R(i) + 1)
        assert z + 2*b <= 8*b*(R(i) + 1 + W(i))
        assert joint(i, b, z)
        if trace:
            print("level", i, "z", z, "disjoint intervals", blocks)
        if i == end:
            assert 8*b == (1 << k)
            assert blocks * (b // 2) >= 1 << (max(0, k - 6) * (k - 3) // 2)
            return z, blocks
        i += 1
        slots = v(i) // 16
        blocks *= slots
        j = 0 if choice == "first" else slots - 1
        left = v(i)*z + j*32*b
        t = (left // (8*b + 1) + 1) * (8*b + 1)
        # The three choices of two high cells in the larger-denominator grid.
        pairs = [(t, t+12*b), (t+4*b, t+16*b+2), (t+8*b+1, t+20*b+1)]
        p, q = next((p, q) for p, q in pairs
                    if all(strip(i, 8*b+1, r, r+2*b) for r in (p, q)))
        z = next(r for r in (p, q) if joint(i, b, r))
        assert left <= z and z + 2*b <= left + 32*b


def possible_rises(k, z):
    """All candidate displacements after the four possible incoming states."""
    h = 1 << k
    i = k - 3
    assert R(i+1) <= z and z+4 <= min(h*(R(i)+1+W(i)), (h+2)*(R(i)+1))
    assert all(strip(i, d, z, z+4) for d in (h, h+1))
    ans = set()
    for x, y in ((0, 0), (0, 1), (1, 0), (1, 1)):
        terms = []
        for _ in range(4):
            terms.append(x+y)
            x, y = y, int(x+y < 2)
        ans.add(next(t for t in range(3) if terms[t:t+2] == [1, 2]))
    return sorted(ans)


def compose(after, before):
    return tuple(after[t] for t in before)


def run_map(x, y, count):
    """Binary powering on the four states (encoded as 2*a + b)."""
    f = tuple(2*b + int((x, y, False)[a+b]) for a in (0, 1) for b in (0, 1))
    g = (0, 1, 2, 3)
    while count:
        if count % 2:
            g = compose(f, g)
        f = compose(f, f)
        count //= 2
    return g


def locate(k, z, budget=256):
    """Compute an exact rise if recent gate runs determine the phase.

    This optional computation is separate from the uniform Lean theorem.
    If several phases survive the budget, return None, never a guess.
    """
    i, h = k - 3, 1 << k
    start = (h+1)*(R(i)+1)
    assert start <= z < (h+2)*(R(i)+1)
    m, g = z, (0, 1, 2, 3)
    for _ in range(budget):
        if len(set(g)) == 1 or m == start:
            break
        p, q = (m-1)//h, (m-1)//(h+1)
        l = max(start, p*h, q*(h+1))
        assert l < m
        g = compose(g, run_map(high(i, p), high(i, q), m-l))
        m = l
    if len(set(g)) == 1:
        state = g[0]
    elif m == start:
        def bit(j):
            return int(not high(i+1, j) and high(i, j//h))
        state = g[2*bit(m-2) + bit(m-1)]
    else:
        return None
    t = run_map(True, True, 1)
    for j in range(3):
        if state in (1, 2) and t[state] == 3:
            return z+j
        state = t[state]
    raise AssertionError("Joint-window transition failed")


def direct(limit):
    a = [0, 1, 1]
    for n in range(3, limit + 1):
        a.append(a[(n-1)//a[n-1]] + a[(n-2)//a[n-2]])
    return a


def audit():
    a = direct(8_000_000)
    for k, n in enumerate([6, 10, 35, 262, 3969]):
        assert a[n:n+2] == [(1 << k)+1, (1 << k)+2]
    i = 0
    while R(i) < len(a):
        for m in range(R(i), min(len(a), R(i)+1+W(i))):
            assert a[m] == v(i) + int(high(i, m))
        i += 1
    print("Direct recurrence and band evaluation agree through n = 8000000 on every applicable band.")
    for k in range(5, 81):
        first, c = window(k)
        last, c2 = window(k, "last")
        assert c == c2 and (c == 1 or first + (1 << (k-2)) <= last)
        for z in (first, last):
            assert possible_rises(k, z) == [0, 1, 2]
            if z + (1 << (k-2)) < len(a):
                n = locate(k, z)
                assert n is not None and a[n:n+2] == [(1 << k)+1, (1 << k)+2]
                for s in range(z, z+(1 << (k-2)), 4):
                    assert any(a[j:j+2] == [(1 << k)+1, (1 << k)+2] for j in range(s, s+3))
    print("Both extreme branches checked at every exponent from 5 through 80.")


def report(k, branch, trace):
    high.cache_clear()
    z, c = window(k, branch, trace)
    offsets = possible_rises(k, z)
    n = locate(k, z)
    # z is an interval endpoint. It need not itself be a rising index.
    data = dict(k=k, branch=branch, z=str(z), z_digits=len(str(z)),
                possible_offsets_before_phase_check=offsets,
                computed_index=str(n) if n is not None else None,
                window_length=str(1 << (k-2)),
                quantity_guaranteed_by_constructed_tree=str(c << (k-4)),
                uniform_bound_exponent=max(k-4, (k-3)*(k-6)//2),
                z_sha256=sha256(str(z).encode("ascii")).hexdigest())
    return data


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("k", type=int, nargs="*")
    parser.add_argument("--branch", choices=("first", "last"), default="first")
    parser.add_argument("--trace", action="store_true")
    parser.add_argument("--save", type=Path)
    args = parser.parse_args()
    if not args.k:
        audit()
    cases = args.k or [5, 6, 8, 16, 32, 64, 128]
    if min(cases) < 5:
        parser.error("The interval construction requires k >= 5.")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(max(4300, (max(cases)+5)**2))
    results = []
    for k in cases:
        data = report(k, args.branch, args.trace)
        results.append(data)
        if args.k:
            print(json.dumps(data))
        else:
            print("k =", k, "z digits =", data["z_digits"],
                  "z =", data["z"] if k <= 16 else data["z"][:15] + "...",
                  "lower bound = 2^" + str(data["uniform_bound_exponent"]))
    if args.save:
        args.save.write_text(json.dumps(results, indent=2) + "\n", encoding="utf8")


if __name__ == "__main__":
    main()

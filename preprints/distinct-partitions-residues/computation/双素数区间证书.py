"""Recompute a fixed compatible interval which admits infinitely many exact translates."""
from bisect import bisect_right
from itertools import groupby
from math import isqrt

LIMIT = 7500
TARGET = 10**64


def partition_table(limit):
    """Euler(x) Q(x) = Euler(x^2), with Euler's pentagonal expansion."""
    kernel = []
    rhs = [0] * (limit + 1)
    rhs[0] = 1
    for j in range(1, isqrt(2*limit) + 1):
        sign = -1 if j % 2 else 1
        for g in [j*(3*j-1)//2, j*(3*j+1)//2]:
            if g <= limit:
                kernel.append((g, sign))
            if 2*g <= limit:
                rhs[2*g] = sign
    q = [1]
    for n in range(1, limit + 1):
        q.append(rhs[n] - sum(s*q[n-g] for g,s in kernel if g <= n))
    return q


def compatible(value, existing):
    return all(value % x and x % value for x in existing)


def longest_interval(values):
    bits = 1
    for value in values:
        bits |= bits << value
    offset = 0
    best = (1, 0)
    for bit, run in groupby(bin(bits)[2:][::-1]):
        length = sum(1 for _ in run)
        if bit == "1" and length > best[1] - best[0] + 1:
            best = (offset, offset+length-1)
        offset += length
    return best


q = partition_table(LIMIT)
assert q[7] == 5
indices = [7]
values = [5]
for n in range(38, 95):
    if q[n] % 2 == 0 and compatible(q[n], values):
        indices.append(n)
        values.append(q[n])
low, high = longest_interval(values)
print("initial indices", indices, "interval", (low, high))
while high - low + 1 < TARGET:
    span = high - low + 1
    j = bisect_right(q, span) - 1
    while j > indices[-1]:
        if q[j] % 2 == 0 and compatible(q[j], values):
            break
        j -= 1
    if j <= indices[-1]:
        raise RuntimeError(f"no extension below {span}")
    assert q[j] <= span
    indices.append(j)
    values.append(q[j])
    high += q[j]
assert all(q[i] == v for i, v in zip(indices, values))
assert all(compatible(v, values[:i]) for i, v in enumerate(values))
assert all(v % 2 == 0 and v % 5 for v in values[1:])
print("count", len(values), "largest index", indices[-1])
print("low", low, "high", high, "length", high-low+1)


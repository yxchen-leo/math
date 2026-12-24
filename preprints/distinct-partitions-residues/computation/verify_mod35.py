"""Independently verify three unit exchanges whose 19 terms all have marks 5 or 7."""
from itertools import combinations, product

SWITCHES = [
    ([31, 43], [32, 33, 40]),
    ([35, 53, 73], [37, 47, 66, 67]),
    ([57, 81, 93], [41, 76, 77, 92]),
]
q = [1] + [0] * 93
for part in range(1, 94):
    for n in range(93, part - 1, -1):
        q[n] += q[n-part]
values = [q[i] for pair in SWITCHES for side in pair for i in side]
assert len(set(values)) == len(values) == 19
assert all(a % b and b % a for a,b in combinations(values,2))
assert all(a % 5 == 0 or a % 7 == 0 for a in values)
sums = [(sum(q[i] for i in a), sum(q[i] for i in b)) for a,b in SWITCHES]
assert sums == [(1950,1951),(45731,45732),(338593,338594)]
assert {sum(choice) for choice in product(*sums)} == set(range(386274,386278))
print("Verified 19 mutually nondividing values, modulus 35, and sums 386274 through 386277.")

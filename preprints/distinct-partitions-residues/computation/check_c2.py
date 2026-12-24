"""Finite coefficients in the A000009 C2 proof. Uses Euler's pentagonal recurrence."""
from math import isqrt

prime = 251
base = 3623
coefficient_index = (23 * prime**2 + 1) // 24
offsets = sorted(
    (k*(3*k + direction)//2, 1 if k % 2 else -1)
    for k in range(1, isqrt(coefficient_index) + 1)
    for direction in (-1, 1)
    if k*(3*k + direction)//2 <= coefficient_index
)
residues = [1]
for n in range(1, coefficient_index + 1):
    total = 0
    for offset, sign in offsets:
        if offset > n:
            break
        total += sign * residues[n-offset]
    residues.append(total % 5)

def legendre(x):
    residue = pow(x, (prime - 1)//2, prime)
    return -1 if residue == prime-1 else residue

assert all(prime % d for d in range(2, isqrt(prime)+1))
assert coefficient_index == 60376
assert (legendre(12), legendre(-23), legendre(-base)) == (1,-1,1)
assert (residues[151], residues[coefficient_index]) == (2,3)
eigenvalue = (residues[coefficient_index] + legendre(12)*legendre(-23)*pow(prime,10,5)) % 5
assert eigenvalue == 2
print("p(151) mod 5 =", residues[151])
print("p(60376) mod 5 =", residues[coefficient_index])
print("Hecke eigenvalue mod 5 =", eigenvalue)
print("first indices:", (base+1)//24, (base*prime**2+1)//24)

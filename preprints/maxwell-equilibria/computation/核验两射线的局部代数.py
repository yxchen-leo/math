"""Cross-check finite jets for the two-ray Coulomb examples over Q and prime fields.

For a cutoff D this computes dim F[x,y,z]/(partial V, (x,y,z)^(D+1)).
The analytic proof in the accompanying note works over characteristic zero.
"""
from fractions import Fraction
from itertools import product


def reduce_coeff(value, prime):
    return value if prime is None else value % prime


def inverse(value, prime):
    return Fraction(1, value) if prime is None else pow(value, -1, prime)


def terms(d):
    return [(i, j, h-i-j) for h in range(d+1)
            for i in range(h+1) for j in range(h-i+1)]


def shift_add(out, poly, shift, coeff, prime):
    for mon, value in poly.items():
        key = tuple(a+b for a,b in zip(mon, shift))
        out[key] = reduce_coeff(out.get(key, 0) + coeff * value, prime)


def zonal_moments(site_count, order, prime):
    """The moment series beginning at degree one is t^(m-1)/prod(1-t/R)."""
    coeff = [0]*(site_count-1) + [1] + [0]*max(0, order-site_count)
    for radius in range(1, site_count+1):
        node = inverse(radius, prime)
        for j in range(1, len(coeff)):
            coeff[j] = reduce_coeff(coeff[j] + node*coeff[j-1], prime)
    return [0] + coeff[:order]


def jet(L, k, order, prime):
    value = {}
    coords = [(1,0,0),(0,1,0),(0,0,1)]
    for axis, count in [(0, L), (2, L+k)]:
        moment = zonal_moments(count, order, prime)
        prev = {(0,0,0): 1}
        curr = {coords[axis]: 1}
        for j in range(1, order+1):
            shift_add(value, curr, (0,0,0), moment[j], prime)
            nxt = {}
            inv = inverse(j+1, prime)
            shift_add(nxt, curr, coords[axis], (2*j+1)*inv, prime)
            for e in coords:
                shift_add(nxt, prev, tuple(2*a for a in e), -j*inv, prime)
            prev, curr = curr, nxt
    return {mon:c for mon,c in value.items() if c}


def local_length(L, k, cutoff, prime):
    mons = terms(cutoff)
    index = {mon:i for i,mon in enumerate(mons)}
    f = jet(L, k, cutoff+1, prime)
    pivots = {}
    for axis, multiplier in product(range(3), terms(cutoff-(L-1))):
        row = {}
        for mon, coeff in f.items():
            if not mon[axis]:
                continue
            key = tuple(a+b-int(i==axis) for i,(a,b) in enumerate(zip(mon,multiplier)))
            if key in index:
                row[index[key]] = reduce_coeff(mon[axis]*coeff, prime)
        while row:
            col = min(row)
            head = row[col]
            if col not in pivots:
                inv = inverse(head,prime)
                pivots[col] = {i:reduce_coeff(v*inv,prime) for i,v in row.items()}
                break
            for i,v in pivots[col].items():
                new = reduce_coeff(row.get(i,0) - head*v, prime)
                if new:
                    row[i] = new
                else:
                    row.pop(i,None)
    return len(mons)-len(pivots)


if __name__ == '__main__':
    for gap in (2,3,4):
        target = 27 + 6*gap
        for p in (None,1009,1013):
            prev = None
            for D in range(4,22):
                dim = local_length(4,gap,D,p)
                if dim == prev:
                    break
                prev = dim
            else:
                raise AssertionError("The local dimensions did not stabilize")
            assert dim == prev == target
            field = 'Q' if p is None else f'F_{p}'
            print(f'L=4, k={gap}, field={field}, D={D}, stable local length={dim}')

"""Reconstruct the mod 3/4 potential in A351871ModThree.lean.
Lean checks all entries internally. This script explains how to find them.
"""
from itertools import product
from pathlib import Path
from collections import Counter

R = range(3)
T = range(4)


def moves():
    for a, b, z in product(R, repeat=3):
        if z:
            if not (a or b):
                continue
            for g, r, s in product(range(12), T, T):
                if g % 3 == 0 or not ((r | s) & 1):
                    continue
                x, y = g*r % 4, g*s % 4
                if x*y % 2:
                    continue
                yield ((a, b, z, x, y), (b, (a+b)*g % 3, (b-z)*g % 3, y, (g+r+s) % 4), g)
        elif b*(a+b) % 3:
            for x, y, t in product((0, 2), repeat=3):
                yield ((a, b, 0, x, y), (b, 1, b*(a+b) % 3, y, t), 80)


def find_table():
    weights = dict.fromkeys(product(R, R, R, T, T), (1, 1))
    edges = list(moves())
    for step in range(10000):
        changed = False
        for i, j, k in edges:
            u, v = weights[j]
            p, q = weights[i]
            need = (v+k-1)//k
            updated = max(p, need), max(q, u+need)
            if (p, q) != updated:
                weights[i] = updated
                changed = True
        if not changed:
            break
    else:
        raise RuntimeError('did not obtain a certificate')
    for i, j, k in edges:
        p, q = weights[i]
        u, v = weights[j]
        if not (0 < v <= k*p and k*u+v <= k*q):
            raise ArithmeticError((i, j, k, p, q, u, v))
    print('transitions',dict(sorted(Counter(k for i,j,k in edges).items())))
    print('nontrivial weights', sum(v != (1, 1) for v in weights.values()))
    return weights


def check_source():
    weights = find_table()
    source = Path(__file__).with_name('A351871ModThree.lean').read_text(encoding='utf-8-sig')
    lines = []
    for a, b, z in product(R, repeat=3):
        cells = [weights[a, b, z, x, y] for x, y in product(T, repeat=2)]
        if all(v == (1, 1) for v in cells):
            continue
        values = ','.join('(%d,%d)' % pair for pair in cells)
        lines.append('  | %d => #[%s]' % (9*a+3*b+z, values))
    lines.append('  | _ => #[]')
    actual = source.split('def table : ℕ → Array (ℕ × ℕ)\n')[1].split('\n\n')[0]
    if actual != '\n'.join(lines):
        raise ArithmeticError('mismatch with the Lean weight table')
    print('Matched all', len(weights), 'weights in Lean, including defaults')


if __name__ == '__main__':
    check_source()

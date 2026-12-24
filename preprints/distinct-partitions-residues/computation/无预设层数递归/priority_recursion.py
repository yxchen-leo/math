"""Exact descending recursion for the first A000009 conjecture (standard Python).

python priority_recursion.py --audit 1000000
python priority_recursion.py --audit-backtracking
python priority_recursion.py --target 24 --width 5
Omit --width for exhaustive branching. The stack has no preset depth.
"""
from argparse import ArgumentParser
from bisect import bisect_right
from itertools import combinations, islice


def product_coefficients(last_index):
    """Coefficients of the distinct-part product through the requested index."""
    q = [1] + [0] * last_index
    for part in range(1, last_index + 1):
        for j in range(last_index, part - 1, -1):
            q[j] += q[j - part]
    return q


def partition_values(limit):
    # Euler's identity E(x)Q(x)=E(x^2), where [x^g]E=(-1)^k at pentagonal g.
    q = [1]
    e = {}
    shifts = []
    k = 1
    while q[-1] <= limit:
        n = len(q)
        if k * (3*k-1)//2 <= n:
            for g in (k*(3*k-1)//2, k*(3*k+1)//2):
                e[g] = (-1)**k
                shifts.append((g, e[g]))
            k += 1
        value = e.get(n//2, 0) if n % 2 == 0 else 0
        for g, coeff in shifts:
            if g > n:
                break
            value -= coeff*q[n-g]
        q.append(value)
    return q


class Pool:
    def __init__(self, maximum):
        self.q = partition_values(maximum)
        self.values = sorted(set(self.q[1:-1]))
        self.keep = {}

    def compatible_below(self, j):
        if j not in self.keep:
            x = self.values[j]
            mask = (1 << j) - 1
            for i, y in enumerate(self.values[:j]):
                if x % y == 0:
                    mask ^= 1 << i
            self.keep[j] = mask
        return self.keep[j]

    def search(self, target, width=None, tagged=False):
        """Return decreasing q values, or None if this search exhausts its branches."""
        cap = len(self.values) if width is None else width
        stack = [(target, (1 << bisect_right(self.values, target)) - 1, cap)]
        chosen = []
        while stack:
            r, available, remaining = stack[-1]
            if r == 0:
                return tuple(chosen)
            if not available or not remaining:
                stack.pop()
                if chosen:
                    chosen.pop()
                continue
            j = available.bit_length()-1
            available ^= 1 << j
            stack[-1] = (r, available, remaining-1)
            x = self.values[j]
            # An untagged term consumes its rank even when we reject that branch.
            if tagged and x % 2 and x % 5:
                continue
            rem = r-x
            small_enough = (1 << bisect_right(self.values, rem)) - 1
            child = available & self.compatible_below(j) & small_enough
            chosen.append(x)
            stack.append((rem, child, cap))
        return None


def audit(maximum):
    if maximum < 24:
        raise ValueError('the audit includes the target 24')
    pool = Pool(maximum)
    # Independent generating-function product verifies every input coefficient.
    assert product_coefficients(len(pool.q) - 1) == pool.q
    first = [next(n for n in range(1,25) if pool.search(n,w) is None) for w in range(1,5)]
    assert first == [7,9,24,24]
    small = [x for x in pool.values if x <= 24]
    all_at_24 = [ys for k in range(1,len(small)+1) for ys in combinations(small,k)
                 if sum(ys) == 24 and all(b % a for a,b in combinations(ys,2))]
    assert all_at_24 == [(6,8,10)]
    top = (0,0)
    for n in range(4, maximum+1):
        ys = pool.search(n,5,tagged=True)
        if ys is None:
            raise AssertionError(f'No width-five tagged path at target {n}')
        assert sum(ys) == n and all(x % 2 == 0 or x % 5 == 0 for x in ys)
        assert all(a>b and a%b for a,b in combinations(ys,2))
        if len(ys) > top[0]:
            top = len(ys),n
    print('First failures for widths 1 through 4:', first)
    print('Unique representation of 24:', all_at_24[0])
    print('Tagged width-five paths checked:',4,'through',maximum)
    print('Largest returned depth and its first target:',*top)


def audit_backtracking():
    """Prove that each target in the listed blocks has a width-five alternative."""
    blocks = [
        (121, 2368800, 21),
        (1546, 7202891259450150410526462720, 37),
        (23485, 521433406203111369843294756480039334027812779016174214333313206106594930550795438354690585343342533572256631585843200, 45),
    ]
    for j, h, width in blocks:
        pool = Pool(h + width)
        assert product_coefficients(j + 1) == pool.q
        assert pool.q[j] == h and pool.q[j + 1] > h + width
        assert all(h % x == 0 for x in pool.values if x <= width)
        for target in range(h + 1, h + width + 1):
            path = pool.search(target, 5, tagged=True)
            assert path and h not in path
            # Replay each rank from scratch against the FULL candidate list.
            used = []
            remaining = target
            for x in path:
                bound = min(remaining, used[-1] - 1) if used else remaining
                indices = range(bisect_right(pool.values, bound) - 1, -1, -1)
                candidates = (pool.values[i] for i in indices)
                legal = (v for v in candidates if all(u % v for u in used))
                assert x in islice(legal, 5) and (x % 2 == 0 or x % 5 == 0)
                used.append(x)
                remaining -= x
            assert remaining == 0
        print(f'q({j})={h}: all {width} consecutive targets force backtracking and have tagged paths.')


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument('--audit',type=int)
    mode.add_argument('--audit-backtracking', action='store_true')
    mode.add_argument('--target',type=int)
    p.add_argument('--width',type=int)
    args = p.parse_args()
    if args.audit_backtracking:
        audit_backtracking()
    elif args.audit is not None:
        audit(args.audit)
    else:
        if args.target < 1 or (args.width is not None and args.width < 1):
            p.error('target and width must be positive')
        print(Pool(args.target).search(args.target,args.width))

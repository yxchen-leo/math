"""Check the integer transfer and cut formula against direct order enumeration."""
import argparse
import csv
from itertools import permutations, accumulate
from collections import Counter
from pathlib import Path
from bisect import bisect_right, insort
from gaps import layers, coefficients, mean, variance, spatial_covariance, Q


def direct(w):
    if not w:
        return []
    s = [w[0]]
    for k in range(1, len(w), 2):
        insort(s, w[k])
        j = bisect_right(s, w[k+1])
        if j < len(s):
            s.pop(j)
    return s


def cut_profile(w):
    # g_i takes one of the ranks j = 0,...,len(w), at most the final endpoint.
    # For a prefix of i times store its best score for every height ceiling.
    if not w:
        return [0]
    row = [int(j >= w[0]) for j in range(len(w)+1)]
    for k in range(1, len(w), 2):
        a, b = w[k:k+2]
        row = list(accumulate((v+(a <= j)-(b <= j)
                               for j, v in enumerate(row)), max))
    return row


def direct_states(order):
    out = Counter()
    for w in permutations(range(1, order+1)):
        s = direct(w)
        assert cut_profile(w) == [bisect_right(s, j) for j in range(order+1)]
        seq = [0]+s+[order+1]
        out[tuple(y-x-1 for x, y in zip(seq, seq[1:]))] += 1
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--last", type=int, default=10)
    ap.add_argument("--orders", type=int, default=5)
    ap.add_argument("--save", action="store_true")
    args = ap.parse_args()
    a, b = [], []
    count = 0
    for m, states in enumerate(layers(args.last)):
        h = max(0, 2*m-1)
        if m <= args.orders:
            v = direct_states(h)
            assert v == states
            count += sum(v.values())
        t = coefficients(states, h)
        b.extend((m, j, x) for j, x in enumerate(t))
        if m <= 5:
            assert spatial_covariance(states, h, 1, 1) == variance(states)
        row = (m, len(states), mean(t, Q(1, 4)), mean(t, Q(1, 2)), mean(t),
               variance(states), int(m <= args.orders))
        print(*row, flush=True)
        a.append(row)
    print(count, "orderings checked against all endpoint cuts.")
    if args.save:
        for name, fields, rows in [
                ("exact", ("m", "states", "EX_quarter", "EX_half", "EX_1", "Var_1", "direct"), a),
                ("centering", ("m", "j", "numerator"), b)]:
            with Path(__file__).with_name(name+".csv").open("w", newline="", encoding="utf-8") as f:
                w = csv.writer(f, lineterminator="\n")
                w.writerow(fields)
                w.writerows(rows)


if __name__ == "__main__":
    main()

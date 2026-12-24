"""Polynomial-time exact enumeration for d=2 via inclusion-exclusion.
Both the line and circle are covered. Python 3.10+ standard library.
"""
from math import comb, factorial


def adjacent(n, weight=1):
    if n < 0:
        raise ValueError("n must be nonnegative")
    d = [[0]*(i+1) for i in range(n+1)]
    d[0][0] = 1
    # A block of h runs of total size a carries (a-1)! cyclic orders.
    total = [[comb(a-1, h-1)*factorial(a-1) if h else 0
              for h in range(a+1)] for a in range(1, n+1)]
    paths, circles = [1], [1]
    for i in range(1, n+1):
        for k in range(1, i+1):
            value = 0
            for h in range(1, k):
                partial = sum(total[a-1][h] * d[i-a][k-h] for a in range(h, i-k+h+1))
                value += comb(k-1, h-1) * partial
            d[i][k] = weight * (value + total[i-1][k])
        paths.append(sum((-1)**(i-k) * d[i][k] for k in range(1, i+1)))
        if i == 1:
            circles.append(weight)
            continue
        cyc = (-1)**i * weight * factorial(i-1)
        for k in range(1, i+1):
            term, remainder = divmod(i*d[i][k], k)
            if remainder:
                raise ArithmeticError("marked run identity failed")
            cyc += (-1)**(i-k) * term
        circles.append(cyc)
    return paths, circles


def main():
    from regular import counts, by_subsets
    for w in [-1, 1, 2, 5]:
        line, round_ = adjacent(24, w)
        if line != counts(24, 2, w):
            raise ArithmeticError("line mismatch")
        if round_[:13] != [by_subsets(i, 2, w, cyclic=True) for i in range(13)]:
            raise ArithmeticError("circle mismatch")
    print("Independent polynomial method agrees through n=24 (line), n=12 (circle)")
    import sys
    import csv
    from pathlib import Path
    if "--save" in sys.argv:
        from saddle import log_prob
        from math import log, lgamma, exp
        a, b = adjacent(120)
        f = Path(__file__).with_name("distance_two.csv")
        with f.open("w", encoding="utf8", newline="") as file:
            w = csv.writer(file, lineterminator="\n")
            w.writerow(("n", "line", "circle", "circle_over_line_approx", "line_over_asymptotic_approx"))
            for i, (x, y) in enumerate(zip(a, b)):
                ratio = exp(log(x)-lgamma(i+1)-log_prob(i-1, i-2, 0)) if i>=2 else ""
                w.writerow([i, x, y, y/x, ratio])
                if i in [20, 40, 60, 80, 100, 120]:
                    print(i, y/x, ratio)


if __name__ == "__main__":
    main()

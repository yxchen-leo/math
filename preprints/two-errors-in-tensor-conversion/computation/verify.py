"""复算讲义的具体例子。Python 3 标准库。有限检查与理论依赖在 README 中另列。"""
from fractions import Fraction as F
from math import log, log2, sqrt, hypot


def require(condition, description):
    if not condition:
        raise ValueError(description)


def supports(d):
    # 各非零项系数均为一。用 0 留作不在连线上的第三个指标。
    y = {(j, j, j) for j in range(d)}
    u = {(0, j, j) for j in range(1, d)}
    u.update((j, 0, j) for j in range(1, d))
    u.update((j, j, 0) for j in range(1, d))
    return y, u


def flattening_ranks(points, d):
    """每一列至多有一个 1 时，在任意域上的秩等于非空行数。"""
    result = []
    for axis in range(3):
        pivots = {}
        for t in sorted(points):
            row, col = t[axis], t[:axis] + t[axis + 1:]
            require(col not in pivots, "列支撑不相交的条件失效")
            pivots[col] = row
        require(set(pivots.values()) == set(range(d)), "有空行")
        result.append(len(set(pivots.values())))
    return result


def check_gap():
    for d in (2, 3, 24, 25, 32, 64):
        y, u = supports(d)
        ranks = flattening_ranks(y, d)
        require(ranks == flattening_ranks(u, d), "展平秩不一致")
        gap = 1.5 * log2(d) - log2(d - 1) - 1.5 * log2(3)
        print(f"d={d:2d}  ranks={ranks}  gap >= {gap:.9f} bit")
    # 负下界不排除真差距为正。首次为正的 d 用整数比较。
    require(all(d**3 <= 27*(d-1)**2 for d in range(2, 25)), "更早发生分离")
    require(25**3 > 27*24**2, "25 尚未分离")
    require(24**2 * 27 == 15552 and 25**3 == 15625, "幂底数")
    print("first strict separation from this bound: 25")


def check_two_errors():
    # 两种误差可以落在同一项。这只演示允许的误差范围。
    b, q = 2, 14
    g, small = 2**q, F(1, 2**b)
    z = 1 - g - small
    require(1 == z + g + small and (2**b * z).denominator == 1, "二进网格")
    require(small / 8 == F(1, 32) and q == 7*b and g % 2**q == 0, "误差尺度")
    # 对数及根式常量用整数、分数核对，打印用浮点数。
    require(35**100 < 32**100 * 2**13, "alpha")
    require(63**50 * 3**75 < 2**418, "几何差距")
    require(3**5 < 2**8 and F(26, 15)**2 > 3, "熵与中心距离")
    rho = F(13, 100) + F(1, 8)
    slope = (F(16, 25) - rho/(1-rho)*F(7, 5)) * F(2, 3)
    offset = F(8, 5)/(1-rho)
    require(slope > F(1, 10) and offset < F(11, 5), "指数界")
    print(f"certified slope >= {slope}, constant <= {offset}")
    print(f"single entry witness: Z={z}, G={g}, L={small}")
    print(f"chi per copy = {6*sqrt(3)-9:.9f}")


def check_local_values():
    # 单位距离，lambda = 1，p = 2，各个 v|p 的权重合计为一。
    # 在无穷位，局部直和尺度变为 3/2。
    last = 0
    for m in (1, 2, 4, 8, 16):
        x = 2**m
        finite_gap = log(2) - log(1+1/x)
        height = log(hypot(1, x))
        infinite_gap = log(2)+height-1.5*log(1+x**(2/3))
        require(finite_gap > last and infinite_gap >= -1e-12, "局部差值")
        require(finite_gap + infinite_gap <= height + 1e-12, "总高度")
        print(f"m={m:2d}  p-gap={finite_gap:.8f}  arch-gap={infinite_gap:.8f}  h={height:.8f}")
        last = finite_gap


if __name__ == "__main__":
    check_gap()
    check_two_errors()
    check_local_values()

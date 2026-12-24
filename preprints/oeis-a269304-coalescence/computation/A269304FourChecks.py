"""A269304, four independent prime factors, exact supporting-plane check.

Every numerical comparison in this file uses integers or rational numbers.
The tangent points only certify the inequalities. They need not be minimizers.
Run without additional packages on Python 3.9 or newer.
"""
from fractions import Fraction as Q
from itertools import permutations

WEIGHTS = (Q(1), Q(4,5), Q(129,500), Q(119,500))
L = Q(121,100)
SLOPE = Q(689,200)
U = Q(1,100)
TANGENTS = {
    "12": (66050, 33950),
    "21": (61692, 38308),
    "123": (57186, 29394, 13420),
    "132": (57348, 17973, 24680),
    "213": (53459, 33195, 13346),
    "231": (53685, 18581, 27735),
    "312": (38217, 37738, 24045),
    "321": (38284, 34558, 27158),
    "1234": (59464, 27984, 12552, 12444),
    "1243": (59503, 27989, 12508, 12508),
    "1324": (59624, 17240, 23136, 12351),
    "1342": (62128, 17499, 16251, 20373),
    "1423": (60007, 16685, 23308, 12888),
    "1432": (62632, 16963, 16963, 20405),
    "2134": (55968, 31567, 12465, 12283),
    "2143": (56035, 31578, 12387, 12387),
    "2314": (56186, 17842, 25972, 12154),
    "2341": (59011, 18156, 16482, 22833),
    "2413": (56562, 17273, 26165, 12682),
    "2431": (59541, 17592, 17225, 22867),
    "3124": (41717, 35927, 22356, 11576),
    "3142": (43905, 36342, 14872, 19752),
    "3214": (41773, 32969, 25258, 11535),
    "3241": (44300, 33436, 15307, 22264),
    "3412": (49360, 21594, 29046, 21594),
    "3421": (50246, 23306, 26447, 23306),
    "4123": (41217, 36308, 22475, 12038),
    "4132": (43512, 36739, 15467, 19749),
    "4213": (41273, 33334, 25394, 11994),
    "4231": (43923, 33819, 15918, 22258),
    "4312": (48636, 22369, 28995, 21648),
    "4321": (49881, 23661, 26457, 23661),
}


def plane_minimum(key, point):
    n = len(key)
    a = [Q(x, 100000) for x in point]
    assert len(a) == n and min(a) > 0 and sum(a[1:]) < 1
    w = [WEIGHTS[int(t)-1] for t in key]
    den = [1-sum(a[i+1:]) for i in range(n)]
    terms = [w[i] / a[i] / den[i] for i in range(n)]
    grad = [-terms[i]/a[i] + sum(terms[j]/den[j] for j in range(i))
            for i in range(n)]
    # On the simplex a>=0, sum(a)<=1, minimize at 0 or a unit vector.
    # For n=4 the extra vertex (1/3,...,1/3) is allowed.
    slopes = [Q(0)] + grad
    if n == 4:
        slopes.append(sum(grad)/3)
    return sum(terms) - sum(g*x for g,x in zip(grad,a)) + min(slopes)


def main():
    assert __debug__, "Run without Python's -O switch"
    assert set(TANGENTS) == {
        ''.join(p) for n in (2,3,4) for p in permutations("1234"[:n])}
    print("Checking",len(TANGENTS),"permutations using exact rational arithmetic")
    for n in (2,3,4):
        values = [(plane_minimum(k,v), k) for k,v in TANGENTS.items() if len(k)==n]
        target = L + SLOPE*(n-1) - U
        lowest, key = min(values)
        assert lowest > target
        print(n, "terms, target",target,"least lower bound",lowest,"order",key)
    total = sum(WEIGHTS)+3*U
    assert SLOPE > L
    bound = Q(1,2)+(total-L/2)/SLOPE
    assert total == Q(1163,500)
    assert bound < 1
    print("When the largest exponent is at most the sum of the other three,",bound)
    uniform = 1 - SLOPE * (1-bound) / (SLOPE+L-1)
    assert uniform == Q(7307,7310)
    print("Uniform bound",uniform,"strict saving",1-uniform)


if __name__ == "__main__":
    main()

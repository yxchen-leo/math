"""Direct odd word checks of the signed first moment and physical multiplicity."""
from collections import Counter


def sigma(a):
    return sum(j << j for j in range(a.bit_length()) if (a >> j) & 1)


def check():
    nseeds = nsigned = nrad = ntie = nreflect = 0
    for n in range(1, 46):
        positions = list(range(1, n+2))
        value = {x: n+2-2*x for x in positions}
        ties = Counter()
        suffix = {x: 1 for x in positions}
        radius = {r: r for r in range(n % 2, n+1, 2)}
        visits = Counter()
        for k in range(1, 14):
            m = n+k
            power = 1 << k
            c, j, total = Counter(), Counter(), Counter()
            for a in range(1, power, 2):
                fee = m*a-sigma(a)
                total[fee % power] += 1
                low = max(1, (fee+1-m)//power+1)
                high = min(n+1, (fee+m)//power)
                for x in range(low, high+1):
                    z = fee+1-power*x
                    assert -m < z < m
                    c[x,z] += 1
                    j[x,z] += a
            for x in positions:
                d = value[x]
                mass = 1 << ties[x]
                assert abs(d) < m
                nseeds += 1
                if d:
                    assert j[x,d]-j[x,-d] == mass*suffix[x]
                    assert mass == c[x,d]+c[x,-d]
                    assert suffix[x] % 2 == 1
                    if ties[x]:
                        assert c[x,d] == c[x,-d]
                        ntie += 1
                        nreflect += d < 0
                else:
                    assert c[x,0] == mass
                for r in range(1,m):
                    s = j[x,r]-j[x,-r]
                    assert (s>0) == (d == r)
                    assert (s<0) == (d == -r)
                    nsigned += 1
                ties[x] += (d == 0)
                suffix[x] = 1 if not d else 2*suffix[x]+(1 if d<0 else -1)
                value[x] = 2*d+(m if d<=0 else -m)
            weights = Counter()
            for h, r in radius.items():
                weights[r] += 1 << visits[h]
            for z in range(1-m,m):
                assert weights[abs(z)] == total[(z-1) % power]
                assert weights[abs(z)] == sum(c[x,z] for x in positions)
                nrad += 1
            radius = {h: abs(m-2*r) for h,r in radius.items()}
            for h,r in radius.items():
                visits[h] += (r == 0)
    print("seed endpoints, signs, congruences, post-tie, post-tie negative:",
          nseeds, nsigned, nrad, ntie, nreflect)


if __name__ == "__main__":
    check()

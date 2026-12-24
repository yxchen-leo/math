"""Independent standard-library check of the coverage and output of the two searches.

Does not import descent.py or re-solve Thue equations. Checks all omitted forms
by elementary obstructions or symmetries, and validates every recorded root.
The completeness of the solution lists is still a PARI/GP input.
"""
import hashlib
import itertools
import json
import math
from collections import Counter
from functools import cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
LIMIT, SUP = 10**10, 10000


def parameters():
    # S=A rad(B). S^2 divides D. Partition its primes according to v_p(D).
    n = max(SUP, math.isqrt(LIMIT))
    primes = [[] for _ in range(n+1)]
    for p in range(2, n+1):
        if not primes[p]:
            for j in range(p, n+1, p):
                primes[j].append(p)
    for s in range(1, n+1):
        ps = primes[s]
        if math.prod(ps) != s:
            continue
        for choices in itertools.product((2, 3, 4), repeat=len(ps)):
            A = B = 1
            for p, e in zip(ps, choices):
                if e == 3:
                    A *= p
                else:
                    B *= p**(e//2)
            if s <= SUP or A**3*B**2 <= LIMIT:
                yield (A,B), (s//A,ps)


@cache
def lattices(A, f):
    # Q=a*x^2+h*x*y+c*y^2 has discriminant -4A/f^2.
    result = {}
    for a in range(1, 2*math.isqrt(A)+3):
        for h in range(-a, a+1):
            c, rem = divmod(h*h+4*A//(f*f), 4*a)
            if rem == 0 and c >= a and h*f % 2 == 0:
                result.setdefault(a, []).append((a,h,c))
    return result


def expand(A, B, d):
    f = 1 if A % 4 != 3 else 2
    for a, qs in lattices(A, f).items():
        m = d*B*a**3*f**2
        for t in range(math.isqrt(m//A)+1):
            s = math.isqrt(m-A*t*t)
            if s*s + A*t*t != m or (s+t) % f:
                continue
            for Q in qs:
                b = f*Q[1]//2
                # Independent binomial formulas for delta*(b+r)^i.
                powers = ((1,0), (b,1), (b*b-A,2*b), (b**3-3*b*A,3*b*b-A))
                F, G = [], []
                for i, (x,y) in enumerate(powers):
                    p, rem1 = divmod(s*x-A*t*y, (f*a)**i)
                    q, rem2 = divmod(s*y+t*x, (f*a)**i)
                    if rem1 or rem2 or (p+q) % f:
                        break
                    F.append((2//f)*math.comb(3,i)*p)
                    G.append((2//f)*math.comb(3,i)*q)
                else:
                    yield tuple(F),tuple(G),Q


def val(F, m, l):
    return sum(k*m**(len(F)-1-j)*l**j for j,k in enumerate(F))


def canonical(F,G,Q):
    def act(P, sign, w):
        return tuple(sign*z*w**i for i,z in enumerate(P))
    return min((act(F,i,w),act(G,j,w),act(Q,1,w))
               for w,i,j in itertools.product((1,-1),repeat=3))


def obstructed(A,B,R,ps,d):
    if (d == 2 and A % 8 != 7) or (d == 1 and B % 2 == 0):
        return True
    for p in ps:
        if A % p == 0:
            if pow(B, (p-1)//math.gcd(3,p-1), p) != 1:
                return True
        elif pow(-A, (p-1)//math.gcd(2,p-1), p) != 1:
            return True
    for q in (7, 9, 13):
        rhs = {B*y**3 % q for y in range(0,q,math.gcd(q,R))}
        lhs = {(1+A*x*x) % q for x in range(0,q,math.gcd(q,A))}
        if not lhs & rhs:
            return True
    return False


@cache
def residue_test(mod,F,G,Q,d,mu,mv):
    # Direct enumeration, using the exact trace equation rather than d*F=2.
    for x,y in itertools.product(range(mod), repeat=2):
        if val(F,x,y) % mod != (2//d) % mod or val(G,x,y) % mu:
            continue
        q = val(Q,x,y)
        if q % mv == 0 and (mod != 8 or d == 2 or q%2):
            return True
    return False


def ruled_out(A,R,ps,d,F,G,Q):
    target = 2//d
    if target % math.gcd(*F):
        return 'content'
    for p in ps:
        if p % 3 != 1:
            continue
        a,b,c,e = F
        if (b*b-3*a*c) % p or (c*c-3*b*e) % p or (b*c-9*a*e) % p:
            continue
        # Hessian identically zero. F is zero, or proportional to a cube.
        z = a if a % p else e
        if pow(z, (p-1)//3, p) != pow(target, (p-1)//3, p):
            return 'cubic_residue'
    for q in (8, 7, 9, 13):
        polys = [tuple(t % q for t in P) for P in (F,G,Q)]
        if not residue_test(q,*polys,d,math.gcd(q,A*target),math.gcd(q,R//math.gcd(d,R))):
            return 'mod_'+str(q)
    return None


def verify():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    kernels = dict(parameters())
    present = set()
    checked = Counter()
    for stem in ('thue','support'):
        meta = json.loads((HERE/(stem+'.json')).read_text(encoding='utf8'))
        path = HERE/(stem+'.jsonl')
        assert hashlib.sha256(path.read_bytes().replace(b'\r\n',b'\n')).hexdigest() == meta['digest']
        assert meta['thueinit_flag'] == 1 and not meta['calibration'] and not meta['hits']
        points = set()
        root_count = rows = 0
        for line in path.read_text(encoding='ascii').splitlines():
            A,B,d,F,G,Q,roots = json.loads(line)
            R,ps = kernels[A,B]
            assert d in (1,2) and (stem=='thue') == (A**3*B**2 <= LIMIT)
            key = A,B,d,canonical(F,G,Q)
            assert key not in present
            present.add(key)
            rows += 1
            # Seven samples suffice for this homogeneous identity of degree 6.
            for m in range(7):
                assert val(F,m,1)**2+A*val(G,m,1)**2 == 4*d*B*val(Q,m,1)**3
            for x,y in roots:
                root_count += 1
                assert val(F,x,y) == 2//d
                u,r = divmod(abs(val(G,x,y)), 2//d)
                v = d*val(Q,x,y)
                assert r == 0 and 1+A*u*u == B*v**3
                if u == 0 or (d == 1 and v%2 == 0):
                    continue
                assert u % A or v % R
                points.add((A,B,u,v))
        assert len(points) == meta['solutions']
        assert root_count == meta['counts']['thue_roots'] and rows == meta['counts']['solved_forms']
        checked['recorded_forms'] += rows
        checked['recorded_roots'] += root_count
        checked['distinct_normalized_points'] += len(points)
    covered = set()
    for (A,B),(R,ps) in kernels.items():
        checked['kernels'] += 1
        for d in [1,2]:
            if obstructed(A,B,R,ps,d):
                checked['obstructed_branches'] += 1
                continue
            for F,G,Q in expand(A,B,d):
                checked['expanded_forms'] += 1
                key = A,B,d,canonical(F,G,Q)
                if key in present:
                    covered.add(key)
                    checked['covered_by_log'] += 1
                    continue
                why = ruled_out(A,R,ps,d,F,G,Q)
                assert why, (A,B,d,F,G,Q)
                checked[why] += 1
    assert checked['kernels'] == 220523
    assert covered == present
    return checked


if __name__ == '__main__':
    print(json.dumps(verify(),indent=2))

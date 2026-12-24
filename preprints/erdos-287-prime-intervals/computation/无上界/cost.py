"""Local Lucas stop rule.  Rigorous bounds on limiting means and finite tests."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from math import isqrt
from pair_gaps import primes
from probe import first_probe, V_mod


def prime_list(x):
    return [i for i, v in enumerate(primes(x)) if v]


def local_count(r):
    """Nonzero q with 2q-1 a nonzero square modulo the odd prime r."""
    b = (r-1)//2 - int(r % 4 == 1)
    if r <= 1000:
        good = {x*x % r for x in range(1, r)}
        assert b == sum((2*a-1) % r in good for a in range(1, r))
    return b


def constants(pair=False, n=160):
    assert 3 <= n <= 10000
    ps = prime_list(10*n+500)
    if len(ps)<n:
        ps = prime_list(18*n)
    assert len(ps)>=n
    survive, size, steps, factor = F(1,2), F(1), F(1,2), F(0)
    for i, r in enumerate(ps[2:n], 3):
        keep = F(local_count(r), r-2 if pair else r-1)
        assert keep <= (F(3,5) if pair else F(1,2))
        stop = survive*(1-keep)
        size += r*stop
        steps += (i-1)*stop
        if not pair:
            factor += survive/(r-1)
        survive *= keep
    # For the (n+1+t)-th prime use p_i<=8*i^2, and survival <= survive*a^t.
    a = F(3,5) if pair else F(1,2)
    u = n+1
    size_tail = 8*survive*(u*u/(1-a)+2*u*a/(1-a)**2+a*(1+a)/(1-a)**3)
    steps_tail = survive*(u/(1-a)+a/(1-a)**2)
    out = dict(size=(size,size+size_tail),steps=(steps,steps+steps_tail))
    if not pair:
        out['factor'] = factor, factor+survive
    return out


def display(pair, digits=12):
    print('Pairs under the uniform fixed-class conjecture' if pair else 'Prime inputs')
    scale=10**digits
    def decimal(n):
        return str(n//scale)+'.'+str(n%scale).zfill(digits)
    for key,(lo,hi) in constants(pair).items():
        a, b = int(lo*scale), -((-hi*scale)//1)
        assert a+1==b
        print(key,decimal(a),decimal(b))


def empirical(limit, detail=False):
    assert limit>=100
    ps = prime_list(isqrt(2*limit)+4)
    data = primes(2*limit)
    all_q, hits, nonsquares = Counter(), Counter(), Counter()
    removed_size = removed_steps = 0
    steps = {r:i-1 for i,r in enumerate(ps,1)}
    steps[2]=1
    factors = squares = checked = 0
    for q in range(7, limit+1, 6):
        if not data[q]:
            continue
        p = 2*q-1
        if p%8==5:
            r, j = 2, 1
        else:
            for i in range(2,len(ps)):
                r = ps[i]
                t = pow(p, (r-1)//2, r)
                if t != 1:
                    j = r if t else None
                    break
            else:
                raise AssertionError(q)
        assert r*r<=p
        all_q[r]+=1
        if isqrt(p)**2!=p:
            nonsquares[r]+=1
        if r*r==p:
            removed_size+=r
            removed_steps+=steps[r]
        if data[p]:
            hits[r]+=1
            assert j is not None
        if j is None:
            assert not data[p] and p%r==0
            factors+=1
            squares+=int(r*r==p)
        if q<=200000 or detail:
            assert first_probe(p)==j
            assert (j is not None and V_mod(q,j,p)==0)==bool(data[p])
            checked+=1
    for name, cnt in [('all',all_q),('nonsquares',nonsquares),('pairs',hits)]:
        total=sum(cnt.values())
        size=sum(r*t for r,t in cnt.items())
        count=sum(steps[r]*t for r,t in cnt.items())
        print(name,total,'sum(T)',size,'sum(steps)',count,
              'means',size/total,count/total,'max',max(cnt))
        if name=='all':
            print('Subtracting prime squares:',removed_size,removed_steps,
                  (size-removed_size)/total,(count-removed_steps)/total)
    print('factor found:',factors,'ratio:',factors/sum(all_q.values()),
          'prime squares:',squares,'Lucas cross-checks:',checked)
    print('r, inputs, pairs')
    for r in sorted(all_q):
        print(r,all_q[r],hits[r])
    if limit==10**7:
        assert sum(hits.values())+2==56157


def main():
    if not __debug__:
        raise ValueError('Use normal Python with assertions enabled.')
    ap=ArgumentParser()
    ap.add_argument('--max',type=int,default=10**7)
    ap.add_argument('--lucas-all',action='store_true')
    a=ap.parse_args()
    display(False)
    display(True)
    empirical(a.max,a.lucas_all)


if __name__=='__main__':
    main()

"""Cross-check binary-form S-part calculations without third-party libraries."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement,product
from random import Random
from binary_s_part import solve,tensor_coefficients,padic,real_count,residue_test,exponents
from check_binary import example
from check_polynomial import mul

if not __debug__:
    raise RuntimeError("Run without -O")


def square(a,p):
    if a==0:
        return True
    odd=False
    while a%p==0:
        a//=p
        odd=not odd
    if odd:
        return False
    return a%8==1 if p==2 else pow(a,(p-1)//2,p)==1


def quadratics():
    t=0
    for a in range(-50,121):
        if not a:
            continue
        f=(-a,0,1)
        assert real_count(f)==(2 if a>0 else 0)
        for p in (2,3,5,7,13,37,101,1031,1000000007):
            assert padic(f,p)==square(a,p)
            assert padic(f[::-1],p)==square(a,p)
            t+=2
    for p in (2,3,5,37,1031):
        # Two residue classes are both singular and split at a later depth.
        f=mul((-p**8,0,1),(1-p**10,-2,1))
        test,rs=residue_test(f,p)
        assert not test and sorted(rs)==[0,1] and padic(f,p)
        nonsquare=next(i for i in range(2,120) if i%p and not square(i,p))
        f=mul((-nonsquare*p**8,0,1),(1-nonsquare*p**10,-2,1))
        assert not padic(f,p)
    print("PASS",t,"quadratic Q_p root tests against the square criterion, plus 10 singular-branch cases")


def factors():
    rng=Random(10477)
    primes=(2,3,5,7,37,101)
    for i in range(80):
        candidates={Q(0),Q(1,2),Q(-7,12),Q(13,5),Q(210**3+17,101**4)}
        rational={}
        coeff=(rng.choice([-6,9]),)
        for x in sorted(candidates):
            k=rng.randrange(4)
            if k:
                rational[str(x)]=k
                for _ in range(k):
                    coeff=mul(coeff,(-x.numerator,x.denominator))
        ds=[2,3,-5,13]
        kinds={z:1+rng.randrange(2) for z in ds}
        for z,k in kinds.items():
            for _ in range(k):
                coeff=mul(coeff,(-z,0,1))
        inf=rng.randrange(3)
        if inf:
            rational["infinity"]=inf
        result=solve(coeff+(0,)*inf,primes)
        assert result["rational_multiplicities"]==rational
        assert result["distinct_geometric_roots"]==len(rational)+2*len(kinds)
        for row in result["nonrational_blocks"]:
            d=[t for t,k in kinds.items() if k==row["multiplicity"]]
            assert row["real_roots"]==2*sum(z>0 for z in d)
            assert row["primes_with_a_root"]==[p for p in primes if any(square(z,p) for z in d)]
    print("PASS 80 forms with signed content, repeated rational and quadratic roots, and both charts")


def vertex_test():
    # Enumerate integral assignments of at most two units independently.
    # An irrational target at a single place represents a pair of conjugates.
    total=0
    for r in range(4):
        for R in combinations_with_replacement((1,2,4),r):
            for places in (1,2,3):
                for I in product((0,1,3),repeat=places+1):
                    d=sum(R)+2*sum(I)
                    if len(R)+2*sum(t>0 for t in I)<3:
                        continue
                    options=[[(None,0,0)]+[(j,v,1) for j,v in enumerate(R)]+
                             ([(-1,z,1),(-1,z,2)] if z else []) for z in I]
                    alpha=0
                    beta=Q(0)
                    for point in product(*options):
                        if sum(a[2] for a in point)>2:
                            continue
                        used=[i for i,v,j in point if i is not None and i>=0]
                        if len(used)!=len(set(used)):
                            continue
                        num=sum(v*j for i,v,j in point[:-1])
                        den=d-point[-1][1]*point[-1][2]
                        assert den>0
                        alpha=max(alpha,num)
                        beta=max(beta,Q(num,den))
                    assert exponents(R,max(I[:-1]),I[-1],d,3,places)==(alpha,beta)
                    total+=1
    print("PASS",total,"exponent formulas vs independent enumeration of integer vertices")


def tensors():
    coeff=tensor_coefficients(example("irrational"))
    assert coeff==[64,0,-64,0,16,0,0,0,0]
    tests=[(coeff,[3],4,"2/3"),(coeff,[3,7],6,"3/4"),(coeff,[7],4,"2/3"),
           (tensor_coefficients(example("eight")),[3],1,"1/7"),
           (tensor_coefficients(example("eight")),[3,7],2,"1/4"),
           (tensor_coefficients(example("paired_loss")),[2,5],4,"1/2"),
           (tensor_coefficients(example("separated_curve")),[5],4,None),
           ([0,-1,1,0],[2],1,"1/2"),([0,-1,1,0],[2,3],2,"2/3"),
           ([1,0,1,0,1],[2],0,"0"),([1,0,0],[2,3],2,None)]
    for f,S,a,b in tests:
        z=solve(f,S)
        assert (z["exponent_vs_height"],z["exponent_vs_value"])==(a,b)
    for c,p in [([1], [3]),([0,0],[3]),([1,1],[4]),([1,1],[]),([1,1],[True])]:
        try:
            solve(c,p)
        except ValueError:
            continue
        raise AssertionError((c,p))
    print("PASS 11 complete tensor/form examples and 5 rejected inputs")


if __name__=="__main__":
    quadratics()
    factors()
    vertex_test()
    tensors()

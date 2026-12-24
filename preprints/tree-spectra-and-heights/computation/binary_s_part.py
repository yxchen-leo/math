"""Limsup exponents of the S-part of a binary form at primitive pairs.

Coefficients low to high in X, including final zeros for roots at infinity.
A binary tensor family in binary_tree.py format may be supplied instead.
No third-party dependencies. Arithmetic uses integers and fractions. Use
modest primes: primality is checked by trial division.
"""
import argparse
import json
from fractions import Fraction as F
from itertools import count
from math import comb, gcd, isqrt, lcm
from pathlib import Path


def trim(a):
    q=list(a)
    while q and not q[-1]:
        q.pop()
    return tuple(q)


def primitive(a):
    a=trim(a)
    if not a:
        return ()
    scale=lcm(*(x.denominator for x in a))
    v=[int(scale*x) for x in a]
    d=gcd(*v)*(1 if v[-1]>0 else -1)
    return tuple(x//d for x in v)


def deriv(a):
    return trim(i*x for i,x in enumerate(a) if i)


def evaluate(a,x,m=0):
    z=0
    for v in reversed(a):
        z=z*x+v
        if m:
            z%=m
    return z


def divide(a,b,p=0):
    if not b:
        raise ZeroDivisionError("Zero polynomial")
    r=list(a)
    out=[0]*max(0,len(a)-len(b)+1)
    while len(r)>=len(b):
        shift=len(r)-len(b)
        u=(r[-1]*pow(b[-1],-1,p))%p if p else F(r[-1],b[-1])
        out[shift]=u
        for i,x in enumerate(b):
            r[i+shift]-=u*x
            if p:
                r[i+shift]%=p
        while r and not r[-1]:
            r.pop()
    return trim(out),tuple(r)


def quotient(a,b):
    q,r=divide(a,b)
    if r:
        raise ArithmeticError("Polynomial division not exact")
    return primitive(q)


def pgcd(a,b,p=0):
    while b:
        a,b=b,divide(a,b,p)[1]
        if not p:
            b=primitive(b)
    if p:
        return tuple((x*pow(a[-1],-1,p))%p for x in a)
    return primitive(a)


def blocks(a):
    """Square-free decomposition over Q, by multiplicity."""
    repeated=pgcd(a,deriv(a))
    part=quotient(a,repeated)
    k=0
    while len(part)>1:
        k+=1
        common=pgcd(part,repeated)
        simple=quotient(part,common)
        if len(simple)>1:
            yield k,simple
        part=common
        repeated=quotient(repeated,common)


def prime(p):
    if type(p)!=int or p<2:
        return False
    return p==2 or (p%2==1 and all(p%q for q in range(3,isqrt(p)+1,2)))


def rational_roots(f):
    """f has no multiple roots. At a good prime lift to an integer large
    enough to reconstruct lead*f_root, an integer by the rational root test.
    """
    L=f[-1]
    df=deriv(f)
    for p in count(2):
        if not prime(p) or L%p==0:
            continue
        roots=[j for j in range(p) if evaluate(f,j,p)==0]
        if all(evaluate(df,j,p) for j in roots):
            break
    bound=abs(L)+max(abs(t) for t in f[:-1])
    for r in roots:
        m=p
        while m<=2*bound:
            m*=m
            r=(r-evaluate(f,r,m)*pow(evaluate(df,r,m),-1,m))%m
        z=(L*r+m//2)%m-m//2
        u=F(z,L)
        if not evaluate(f,u):
            yield u


def real_count(f):
    if len(f)<2:
        return 0
    chain=[f,deriv(f)]
    while len(chain[-1])>1:
        rest=divide(chain[-2],chain[-1])[1]
        if not rest:
            raise ArithmeticError("Sturm calculation needs a square-free polynomial")
        # Clear denominators and common factors without changing the sign.
        scale=-1 if rest[-1]>0 else 1
        chain.append(tuple(scale*x for x in primitive(rest)))
    def changes(s):
        signs=[h[-1]*s**(len(h)-1)>0 for h in chain]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    return changes(-1)-changes(1)


def multiply_mod(a,b,f,p):
    if not a or not b:
        return ()
    u=[0]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):
            u[i+j]=(u[i+j]+v*w)%p
    return divide(trim(u),f,p)[1]


def power_mod(a,n,f,p):
    result=(1,)
    while n:
        if n%2:
            result=multiply_mod(result,a,f,p)
        n//=2
        if n:
            a=multiply_mod(a,a,f,p)
    return result


def linear_residues(f,p):
    """All linear factors of a split square-free polynomial over F_p."""
    if len(f)<2:
        return
    if len(f)==2:
        yield -f[0]*pow(f[1],-1,p)%p
        return
    if p<=31:
        yield from (r for r in range(p) if not evaluate(f,r,p))
        return
    for a in range(p):
        v=power_mod((a,1),(p-1)//2,f,p)
        u=trim([((v[0] if v else 0)-1)%p,*v[1:]])
        g=pgcd(f,u,p)
        if 1<len(g)<len(f):
            yield from linear_residues(g,p)
            yield from linear_residues(divide(f,g,p)[0],p)
            return
    raise ArithmeticError("Failed to split a polynomial with distinct linear factors")


def residue_test(f,p):
    """Return a simple root flag and, when needed, the singular root list."""
    a=trim(x%p for x in f)
    if len(a)<=1:
        return False,()
    if p<=31:
        roots=tuple(r for r in range(p) if evaluate(a,r,p)==0)
        return any(evaluate(deriv(a),r,p) for r in roots),roots
    power=list(power_mod((0,1),p,a,p))
    power.extend([0]*max(0,2-len(power)))
    power[1]=(power[1]-1)%p
    g=pgcd(a,trim(power),p)
    if len(g)<=1:
        return False,()
    singular=pgcd(g,trim(x%p for x in deriv(a)),p)
    if len(singular)<len(g):
        return True,()
    return False,tuple(linear_residues(g,p))


def padic(f,p):
    """Existence of a Q_p root in either integral chart. Each singular
    residue class is rescaled and tested again. Square-free input prevents
    infinite descent. No depth cutoff and no floating point root finding.
    """
    if len(f)<=1:
        return False
    work=[primitive(f),primitive(reversed(f))]
    seen=set()
    while work:
        g=work.pop()
        if g in seen:
            continue
        seen.add(g)
        simple,bad=residue_test(g,p)
        if simple:
            return True
        for r in bad:
            h=[p**j*sum(g[i]*comb(i,j)*r**(i-j) for i in range(j,len(g))) for j in range(len(g))]
            work.append(primitive(h))
    return False


def exponents(weights,local,real,degree,distinct,places):
    rational=sorted([*weights,0,0],reverse=True)
    r,s=rational[:2]
    a=max(r,2*local) if places==1 else max(2*local,r+max(local,s))
    if distinct<3:
        return a,None
    vals=[F(a,degree)]
    for i,t in enumerate(rational[:-2]):
        vals.append(F(max(local,s if i==0 else r),degree-t))
    if real:
        vals.append(F(max(r,local),degree-real))
    return a,max(vals)


def solve(coeff,primes):
    if len(coeff)<2 or not any(coeff) or any(type(x)!=int for x in coeff):
        raise ValueError("Expected a nonzero integer homogeneous form of positive degree")
    if not primes or not all(prime(p) for p in primes):
        raise ValueError("Supply a finite nonempty set of primes")
    primes=sorted(set(primes))
    a=primitive(coeff)
    order=len(coeff)-len(a)
    rational={"infinity":order} if order else {}
    local={p:0 for p in primes}
    real=0
    distinct=int(order>0)
    nonrational=[]
    counted=order
    for k,h in blocks(a):
        distinct+=len(h)-1
        counted+=k*(len(h)-1)
        roots=list(rational_roots(h))
        for z in roots:
            h=quotient(h,(-z.numerator,z.denominator))
            rational[str(z)]=k
        if len(h)<=1:
            continue
        nr=real_count(h)
        if nr:
            real=max(real,k)
        visible=[]
        for p in primes:
            if padic(h,p):
                visible.append(p)
                local[p]=max(local[p],k)
        nonrational.append(dict(multiplicity=k,coefficients=list(h),real_roots=nr,
                                primes_with_a_root=visible))
    if counted!=len(coeff)-1:
        raise ArithmeticError("Incorrect total degree")
    A,B=exponents(rational.values(),max(local.values()),real,counted,distinct,len(primes))
    return dict(degree=counted,content=gcd(*coeff),distinct_geometric_roots=distinct,
                rational_multiplicities=rational,nonrational_blocks=nonrational,primes=primes,
                exponent_vs_height=A,exponent_vs_value=str(B) if B is not None else None)


def tensor_coefficients(obj):
    from binary_tree import homogeneous
    h=homogeneous(obj)
    if h["delta_identically_zero"]:
        raise ValueError("Identically zero tree discriminant")
    v=list(map(F,h["coefficients_low_to_high"]))
    if any(x.denominator!=1 for x in v):
        raise ArithmeticError("Integral tree discriminant expected")
    return list(map(int,v))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    source=parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--coeff",nargs="+",type=int,help="coefficients of Y^n, X Y^(n-1), ..., X^n")
    source.add_argument("--tensor",type=Path,help="homogeneous binary tree tensor in JSON")
    parser.add_argument("--primes",nargs="+",required=True,type=int)
    args=parser.parse_args()
    try:
        data=args.coeff if args.coeff else tensor_coefficients(json.loads(args.tensor.read_text(encoding="utf-8-sig")))
        print(json.dumps(solve(data,args.primes),indent=2,ensure_ascii=False))
    except (ValueError,ArithmeticError,OSError,TypeError,KeyError) as err:
        parser.error(str(err))


if __name__=="__main__":
    main()

"""Small-degree factor sieve for modular.py. Pure Python 3.10+, no FLINT.
All coefficients are in ascending order. A spanning-set trace separates
different irreducible factors of a given degree, with no random choices.
"""
from exceptional import trim
from array import array

def monic(F,p):
    if not F or F[-1]==1:return F
    u=pow(F[-1],-1,p)
    return [a*u%p for a in F]

def divrem(F,G,p):
    assert G and G[-1]==1
    if len(F)<len(G):return [],F
    R=F[:]
    Q=[0]*(len(F)-len(G)+1)
    for i in range(len(Q)-1,-1,-1):
        k=Q[i]=R.pop()
        if k:
            for j in range(len(G)-1):R[i+j]=(R[i+j]-k*G[j])%p
    return trim(Q),trim(R)

def exact(F,G,p):
    Q,R=divrem(F,G,p)
    assert not R
    return Q

def gcd(F,G,p):
    while G:
        G=monic(G,p)
        F,G=G,divrem(F,G,p)[1]
    return monic(F,p)

def frobenius(H,F,p):
    """H(X)^p mod the monic F, by reducing H(X^p) from high to low.
    Each 32-bit digit in the integer accumulator is one coefficient.
    We only add nonnegative multiples of (-F mod p) without its top
    term. Discarded high coefficients cannot affect lower digits.
    """
    n=len(F)-1
    assert F[-1]==1 and n>0
    if len(H)<2:return H
    m=p*(len(H)-1)
    assert (m+2)*(p-1)**2<2**32
    v=array('I',[0])*(m+1)
    assert v.itemsize==4
    v[::p]=array('I',H)
    import sys
    if sys.byteorder=='big':v.byteswap()
    r=int.from_bytes(v.tobytes(),'little')
    t=array('I',((-x)%p for x in F[:-1]))
    if sys.byteorder=='big':t.byteswap()
    B=int.from_bytes(t.tobytes(),'little')
    for i in range(m,n-1,-1):
        k=((r>>(32*i))&0xffffffff)%p
        r+=(k*B)<<(32*(i-n))
    rest=(r&((1<<(32*n))-1)).to_bytes(4*n,'little')
    t=array('I')
    t.frombytes(rest)
    if sys.byteorder=='big':t.byteswap()
    return trim([a%p for a in t])

def split(F,i,p):
    """F is squarefree, every irreducible factor has degree i."""
    d=len(F)-1
    assert d%i==0 and d>0
    if d==i:
        yield F
        return
    # Under the Chinese-remainder isomorphism the coordinatewise trace
    # is onto F_p^(d/i). Some monomial has nonconstant trace vector.
    for j in range(1,d):
        v=[0]*j+[1]
        t=[0]*d
        for k in range(i):
            for l,a in enumerate(v):t[l]=(t[l]+a)%p
            if k+1<i:v=frobenius(v,F,p)
        if not any(t[1:]):continue
        for b in range(p):
            g=gcd(F,trim([(t[0]-b)%p]+t[1:]),p)
            if 1<len(g)<len(F):
                yield from split(g,i,p)
                yield from split(exact(F,g,p),i,p)
                return
    raise ArithmeticError(('trace failed',F,i,p))

def small_factors(F,p,D):
    """Enumerate every monic irreducible factor of degree <=D, with multiplicity."""
    assert p>1 and all(p%i for i in range(2,p))
    F=monic(F,p)
    H=[0,1]
    for i in range(1,D+1):
        if len(F)==1:return
        if len(F)-1<2*i:
            # All remaining irreducible degrees are >= i.
            if len(F)-1<=D:yield F,1
            return
        H=frobenius(H,F,p)
        J=H+[0,0]
        J[1]=(J[1]-1)%p
        G=gcd(F,trim(J),p)
        if len(G)<2:continue
        # X^(p^i)-X is squarefree. Its irreducible factors have degrees
        # dividing i. The smaller degrees were removed with multiplicity.
        for A in split(G,i,p):
            F=exact(F,A,p)
            e=1
            while len(F)>=len(A):
                Q,R=divrem(F,A,p)
                if R:break
                F=Q
                e+=1
            yield A,e
        if len(F)>1:H=divrem(H,F,p)[1]

"""Rational eigenvalues in all rational Floquet fibres.
Only integer arithmetic. See 有理相位与海森堡图.md for the proof.
"""
from math import gcd,lcm
from functools import lru_cache
import json
import edge_audit as a
if not __debug__:raise RuntimeError("Keep Python assertions enabled")

# For E > 0 all candidates. Extend by parity of the discriminant.
hits={1:{1:1,2:-3,4:-3},2:{1:2,2:0,3:-4,8:4},3:{1:3},4:{1:4}}
upper=[201,263,50,6]

@lru_cache(None)
def power_sums(q):
    # Newton sums of roots of Phi_q for k=0, ..., q-1.
    p=a.phi(q)
    n=len(p)-1
    out=[n]
    for k in range(1,q):
        b=k*p[n-k] if k<=n else 0
        out.append(-b-sum(p[n-i]*out[k-i] for i in range(1,min(k-1,n)+1)))
    # The primitive-root set is invariant under conjugation.
    assert out[:0:-1]==out[1:]
    return out

def calc(q,E):
    # Reduce first. Use traces of squares of the remainders.
    p=a.phi(q)
    r=a.monic_divmod(a.disc(q,E),p)[1]
    s=power_sums(q)
    t=sum(x*sum(y*s[(i+j)%q] for j,y in enumerate(r)) for i,x in enumerate(r))
    assert t>=0 and (t==0)==(not r)
    if t>16*s[0]:return None
    assert len(r)<=1,(E,q,r)
    return r[0] if r else 0

def eig(q,E):
    """Returns (discriminant value, multiplicity within a matching q-block)."""
    if E==0:return (0,1) if q%2 else (4*(-1)**(q//2),2)
    w=hits.get(abs(E),{}).get(q)
    if w is None:return None
    return (w if E>0 or q%2==0 else -w,1)

def count(r,s,m):
    """The number of ordered root pairs of orders dividing r and s
    whose four-term trace sum equals integer m."""
    if m==0:return 2*gcd(r,s)*(lcm(r,s)%2==0)-(r%2==0)-(s%2==0)
    # (order of first root, order of second root, number of ordered pairs)
    data={
      1:((1,3,2),(3,1,2),(4,6,4),(6,4,4),(10,10,8)),
      2:((1,4,2),(4,1,2),(6,6,4)),
      3:((1,6,2),(6,1,2)),
      4:((1,1,1),)
    }
    switch={1:2,2:1,3:6,6:3,4:4,10:5,5:10}
    v=0
    for i,j,b in data[abs(m)]:
        if m<0:i,j=switch[i],switch[j]
        if r%i==0 and s%j==0:v+=b
    return v

def torus(q,r,s,E):
    """Multiplicity on a magnetic torus of side lengths q*r and q*s."""
    h=eig(q,E)
    return 0 if not h else q*h[1]*count(r,s,h[0])

def heisenberg(n,E):
    """Standard four-generator unnormalised adjacency, with repetitions."""
    return sum((len(a.phi(q))-1)*torus(q,n//q,n//q,E)
               for q in range(1,n+1) if not n%q)

def degree8():
    # Discriminant at denominator 8, linear dependence on z+z^-1=z-z^3.
    for E in range(-4,5):
        h=a.disc(8,E)
        h[0]-=E**8-16*E**6+72*E**4-96*E**2+4
        h[1]-=-8*E**4+32*E**2
        h[3]+=-8*E**4+32*E**2
        assert not a.monic_divmod(h,a.phi(8))[1]
    assert 8*2**7-96*2**5+288*2**3-192*2==-128
    assert -32*2**3+64*2==-128

def main():
    degree8()
    ans={}
    n=0
    for E in range(-4,5):
        if not E:continue
        ans[E]={}
        for q in range(1,upper[abs(E)-1]+1):
            x=calc(q,E)
            n+=1
            if x is not None:ans[E][q]=x
            assert eig(q,E)==(None if x is None else (x,1))
    assert n==1040
    return dict(nonzero_cases=n,integer_values=ans,degree8_verified=True,
                energy_order=list(range(-4,5)),
                heisenberg={n:[heisenberg(n,E) for E in range(-4,5)]
                            for n in (2,3,4,5,6,7,8,9,10,12,24,60,120)})
if __name__=='__main__': print(json.dumps(main(),indent=2))

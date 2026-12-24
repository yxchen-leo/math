"""Exact endpoint counts, a partial derivative and a failed integral test."""
from collections import Counter
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import sys,json

h=int.bit_count
root=Path(__file__).resolve().parent


def ln_interval(x,n=28):
    z=(x-1)/(x+1)
    assert x>0 and abs(z)<Q(1,2)
    s=2*sum(z**j/j for j in range(1,2*n,2))
    err=2*abs(z)**(2*n+1)/((2*n+1)*(1-z*z))
    return s-err,s+err


def general(k,r):
    # For each binary borrow, the number of digits changed by one.
    R=1<<k
    L=1<<r
    assert k>=2 and L>=k
    runs=L
    diff=0
    W=0
    for j in range(k):
        v=1-j
        cnt=1<<(k-1-j)
        runs+=abs(v)*cnt
        H=sum(h(i) for i in range(abs(v)))
        term=-v*(L-abs(v))+v*r-2*((v>0)-(v<0))*H
        diff+=cnt*term
        W+=v*cnt
    assert runs==L+R-k and W==k and abs(diff+k*L)<=k*r+6*R
    return runs,diff


def explicit(k,r):
    N=(1<<k)+1
    w=[N-(1<<j) for j in range(k)]+[N<<j for j in range(r)]
    assert len(set([1]+w))==1+k+r
    b={0:0}
    for a in w:
        assert not set(b).intersection({x+a for x in b})
        b.update({x+a:i+1 for x,i in b.items()})
    check={N*(z+h(d))-d:h(d)+h(z) for d in range(1<<k) for z in range(1<<r)}
    assert len(b)==1<<(k+r) and b==check
    a=sum(i for x,i in b.items() if x-1 not in b)
    c=sum(i for x,i in b.items() if x+1 not in b)
    left=sum(x-1 not in b for x in b)
    assert general(k,r)==(left,c-a)
    return w,b,left,a,c


def full_hessian(w,b):
    # Use the center formula in terms of the sign mean and the fiber size,
    # independently of the telescope over consecutive integer intervals.
    m=len(w)+1
    a=Q(0)
    l=Q(0)
    diag=Q(0)
    for x in set(b)|{y+1 for y in b}:
        pairs=[(2*i-1,2*(b[x-i]+i)-m) for i in (0,1) if x-i in b]
        r=len(pairs)
        mean=Q(sum(i for i,t in pairs),r)
        diag+=r*mean**2
        a+=mean*sum(t for i,t in pairs)
        if r==2:l+=sum(i*t-1 for i,t in pairs)
    return tuple(z/(1<<m) for z in (diag,a,l))


def partial(b,p):
    q=1-p
    n=max(b.values())
    prob={x:p**i*q**(n-i) for x,i in b.items()}
    assert sum(prob.values())==1
    rows=Counter()
    for x,u in prob.items():
        z=(q*u+p*prob.get(x-1,0))/(p*u+q*prob.get(x+1,0))
        rows[z]+=u
    lo=hi=Q(0)
    for z,w in rows.items():
        a,c=ln_interval(z)
        lo+=w*a
        hi+=w*c
    return lo,hi


def inverse_test():
    p=Q(1,25)
    q=1-p
    eps=Q(1,10**6)
    H=0
    for i in range(6):
        x=comb(5,i)*p**i*q**(5-i)
        a=i/p-(5-i)/q
        dx=x*a
        ddx=x*(a*a-i/p**2-(5-i)/q**2)
        H+=(-ddx+2*dx**2/(x+eps))/(x+eps)**2
    assert -43304654 < H < -43304653
    return [H.numerator,H.denominator]


def main():
    if not __debug__:raise ValueError('assertions must be enabled')
    for k in range(2,8):
        for r in range(3,10):
            explicit(k,r)
    for k in range(2,81):
        general(k,k+(k-1).bit_length())
    w,b,R,a,c=explicit(4,7)
    diag,linear,logs=full_hessian(w,b)
    assert (R,a,c)==(140,1010,530)
    assert (diag,linear,logs)==(Q(R,2048),Q(R+c-a,2048),Q(a-c,2048))
    l,u=ln_interval(Q(2))
    assert u<Q(7,10)
    assert Q(-14238,10**6) < 4*(linear+l*logs) < 4*(linear+u*logs)<Q(-14236,10**6)
    lo,hi=partial(b,Q(49,100))
    assert Q('-0.000096689') < lo<=hi < Q('-0.000096688')
    out=dict(weights=[1]+sorted(w),unshifted=len(b),runs=R,left_cardinality=a,
             right_cardinality=c,explicit_models=42,counting_models=79,
             diagonal=str(diag),row_constant=str(linear),row_ln2=str(logs),
             diagonal_point='49/100',derivative_interval=['-0.000096689','-0.000096688'],
             reciprocal_test_second_derivative=inverse_test())
    path=root/'data'/'audit_row.json'
    if '--write' in sys.argv:path.write_text(json.dumps(out,indent=2)+'\n',encoding='utf8',newline='\n')
    else:assert out==json.loads(path.read_bytes())
    print('OK',R,c-a,str(diag),float(4*(linear+l*logs)),float(lo))


if __name__=='__main__':main()

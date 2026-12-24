"""Small independent oracle for lift.py. Does not import Lean or access the network."""
from lift import *
import random
def formal_square(k,j):
    # Interpolate the full XOR on 2d+1 powers of two. All the arguments
    # here have coefficients of magnitude <= 44 and d <= 4.
    from fractions import Fraction
    d=len(k)-1
    coeff=[]; weights=[1]
    for e in range(20,20+2*d+1):
        q=1<<e
        u=evalpoly(q,k)
        v=u*u^((u+j)*(u+j))
        a=Fraction(v-evalpoly(q,coeff),evalpoly(q,weights))
        coeff.append(0)
        for i,c in enumerate(weights):coeff[i]+=a*c
        weights=[-q*weights[0]]+[weights[i-1]-q*weights[i]for i in range(1,len(weights))]+[weights[-1]]
    assert all(a.denominator==1 for a in coeff)
    coeff=list(map(int,coeff))
    if not sq(coeff[0]) or not coeff[0]:return
    y=[isqrt(coeff[0])]
    for i in range(1,d//2+1):
        r=coeff[i]-sum(y[m]*y[i-m]for m in range(1,i))
        if r%(2*y[0]):return
        y.append(r//(2*y[0]))
    if all(coeff[i]==sum(a*b for j,a in enumerate(y) for k,b in enumerate(y) if j+k==i) for i in range(2*d+1)):return y
def check():
    assert __debug__
    n=0
    for x,y,c in product(range(-5,6),repeat=3):
        for u in range(-32,33):
            v=(x+2*c*u)^(y+2*(c+1)*u)
            assert inverse(x,y,v,c)==u
            n+=1
    print('Signed inverse tests',n)
    n=0
    rand=random.Random(224242)
    for js,cs in [((1,-1),[-44,-4,0,4,24,44]),((1,2),[-5,0,3])]:
        for c in cs:
            for d in (2,4):
                for _ in range(110):
                    k=[c]+[rand.randint(-5,5)for _ in range(d-1)]+[rand.randint(1,6)]
                    low=k[:d//2+1]
                    computed=lift(low,js)
                    roots={j:formal_square(k,j)for j in js}
                    ok=all(roots.values())
                    assert ok==(isinstance(computed,tuple) and computed[0]==k)
                    if ok:assert computed[1]==roots
                    n+=1
    print('Interpolation tests',n)
    for i in range(1,9):
        for k in [2,4,8,16,32]:
            expected=[0]*i+[-k]+[0]*(i-1)+[k*k//2]
            a,r=lift([0]*i+[-k])
            assert a==expected and all(formal_square(a,j)==r[j] for j in (1,-1)) if i<=2 and k<=8 else a==expected
    print('Known family tests',40)
if __name__=='__main__':check()

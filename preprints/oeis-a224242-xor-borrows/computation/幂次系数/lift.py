"""Layer-by-layer inverse for polynomial XOR families over a large power of two Q.
All bit operations on (possibly negative) coefficients use signed infinite XOR.
At most one upper half of k is compatible with a prescribed lower half, given
the degrees of the two square roots. No cutoffs on the upper coefficients.
"""
from math import isqrt
from itertools import product
from collections import Counter
def sq(r):return r>=0 and isqrt(r)**2==r
def evalpoly(t,p):return sum(a*t**i for i,a in enumerate(p))
def conv(p,i):
    return sum(p[j]*p[i-j]for j in range(max(0,i-len(p)+1),min(i+1,len(p))))
def inverse(x,y,t,c):
    """Solve (x + 2cu) XOR (y + 2(c+1)u) = t in integers."""
    if (x^y^t)&1:return
    if c==0:return ((x^t)-y)//2
    # Nonnegative XOR bounds |a-b|. For negative XOR, complement
    # the second integer, bounding |a+b+1| instead.
    bound=(t+abs(x-y))//2 if t>=0 else ((~t)+abs(x+y+1))//abs(4*c+2)
    u=0
    for v in range(bound.bit_length()+1):
        d=(x+2*c*u)^(y+2*(c+1)*u)^t
        u|=(d&(2<<v))>>1
    if u>bound:u-=2<<bound.bit_length()
    if ((x+2*c*u)^(y+2*(c+1)*u))==t:return u
def lift(low,js=(1,-1)):
    assert len(low)>=2 and js in ((1,-1),(1,2))
    # k = low[0] + ... + low[h] Q^h + ... + a_(2h) Q^(2h)
    # Both roots must have degree <= h.
    h=len(low)-1
    k=list(low)
    res={j:[]for j in js}
    minus={j:0 for j in (0,*js)}
    for i in range(2*h+1):
        common=conv(k,i)
        x=common-minus[0]
        signs={0:int(x<0)}
        new=None
        for j in js:
            borrow=minus[j]
            adjust=(minus[0]^borrow)
            y=common-borrow+j*j*(i==0)
            r=res[j]
            if i<=h:
                val=y+2*j*k[i]
                d=((x^val)+adjust)
                if i==0:
                    if not d or not sq(d):return 0
                    r.append(isqrt(d))
                else:
                    gap=d-conv(r,i)
                    if gap%(2*r[0]):return i
                    r.append(gap//(2*r[0]))
            else:
                needed=conv(r,i)
                if new is None:
                    assert j==1
                    new=inverse(x,y,needed-adjust,k[0])
                    if new is None:return i
                val=y+2*(k[0]+j)*new
                if ((x+2*k[0]*new)^val)+adjust!=needed:return i
                signs[0]=int((x+2*k[0]*new)<0)
            signs[j]=int(val<0)
        if i>h:k.append(new)
        minus=signs
    if k[-1]<=0 or len(set(minus.values()))>1:return -1
    shift=5+2*max(map(int.bit_length,k))+h
    for e in range(shift,shift+4*h+1):
        t=1<<e
        val=evalpoly(t,k)
        assert all((val**2^(val+j)**2)==evalpoly(t,res[j])**2 for j in js)
    return k,res
def trybox(h,limits,js=(1,-1),constant=0):
    assert h==len(limits)
    counts=Counter()
    for p in product(*(range(-l,l+1) for l in limits)):
        result=lift((constant,*p),js)
        if isinstance(result,int):counts[result]+=1
        else:
            counts['OK']+=1
            if counts['OK']<=10:print(result,flush=True)
    return counts
if __name__=='__main__':
    print(lift([0,-2]))
    for js in [(1,-1),(1,2)]:
        print(js,trybox(2,[90,160],js),flush=True)
        print(js,trybox(3,[10,15,25],js),flush=True)

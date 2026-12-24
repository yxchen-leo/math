"""Finite cases of Ding, Newton and Zeng, Conjecture 11.4.

Only Python integers and exact comparisons. Each product is packed in a base
larger than the sum of its coefficients, separately before subtraction.
"""
import math
from itertools import accumulate
from collections import Counter

def row(k, j, radix):
    h = math.factorial(k)//(math.factorial(k-2*j)*math.factorial(j))
    count = Counter(range(k))
    count.update(range(k+2*j))
    count.subtract(range(1,2*j,2))
    count.subtract(range(1,4*j,2))
    if min(count.values(), default=0) < 0:
        raise ArithmeticError('linear factor underflow')
    return (h << (2*k+j))*math.prod((2*radix+3+i)**v for i,v in count.items() if v)

def terms(k, radix):
    return [row(k,j,radix) for j in range(k//2+1)]

def raw(k):
    bound = max(((k+1)*sum(terms(k,1)))**2,
                k*k*sum(terms(k-1,1))*sum(terms(k+1,1)))
    width = (bound.bit_length()+7)//8
    radix = 1 << (8*width)
    if not bound < radix:
        raise ArithmeticError('packing bound')
    x,y,z = [terms(q,radix) for q in (k-1,k,k+1)]
    table = [[0]*(k+1) for i in range(4*k+1)]
    def unpack(s,p):
        out = memoryview(abs(p).to_bytes(width*len(table),'little'))
        for i in range(len(table)):
            table[i][s] += (1 if p >= 0 else -1)*int.from_bytes(out[i*width:(i+1)*width],'little')
    for s in range(k+1):
        a = sum(y[j]*y[s-j] for j in range((s+1)//2,min(s+1,len(y))) if 0<=s-j<len(y))
        if s%2 == 0 and s//2<len(y):
            a = 2*a-y[s//2]*y[s//2]
        else:
            a *= 2
        b = sum(x[j]*z[s-j] for j in range(len(x)) if 0<=s-j<len(z))
        unpack(s, (k+1)**2*a)
        unpack(s, -k*k*b)
    return table

def pos(d, depth=0):
    # Bernstein coefficients times k!, all on [0,1].
    k = len(d)-1
    fac = [math.factorial(i) for i in range(k+1)]
    b = [sum(d[j]*fac[i]//fac[i-j]*fac[k-j] for j in range(i+1)) for i in range(k+1)]
    def rec(a,l):
        if min(a) >= 0:
            return l
        if l>24 or min(a[0],a[-1])<0:
            raise ArithmeticError(('negative endpoint or depth',len(d),l))
        left=[];right=[]
        for j in range(k+1):
            left.append(a[0]<<(k-j))
            right.append(a[-1]<<(k-j))
            a=[g+h for g,h in zip(a,a[1:])]
        return max(rec(left,l+1),rec(right[::-1],l+1))
    return rec(b,depth)

def finite(n):
    c=Counter()
    for k in range(1,n+1):
        for d in raw(k):
            if min(d)>=0:
                c['positive']+=1
                continue
            r=d
            if d[1]<0 and len(d)>2 and d[0]>0 and 4*d[0]*d[2]>=d[1]*d[1]:
                r=d[3:]
            if min(accumulate(r),default=0)>=0:
                c['prefix' if r is d else 'quadratic and prefix']+=1
            else:
                c['Bernstein depth '+str(pos(d))]+=1
        if k%16==0:print('verified through',k,flush=True)
    if sum(c.values())!=2*n*n+3*n:
        raise ValueError('row count')
    return dict(c)

if __name__ == '__main__':
    print(finite(63))

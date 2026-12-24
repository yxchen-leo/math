"""Independent enumeration for A372915 and reduction A372916.R1.H1.
The congruence is solved with the inverse of q/g modulo p/g.
For small inputs we cross-check by enumerating all vertex triples in the box.
"""
from collections import Counter
from itertools import combinations
from math import gcd
def ray(n):
    for p in range(1, n+1):
        for q in range(n+1):
            g=gcd(p,q)
            if 2*n%g: continue
            u=p//g
            v=q//g
            d=2*n//g
            a=(-d*pow(v,-1,u))%u
            b=(v*a+d)//u
            x,y=a,b
            while x<=n and y<=n:
                assert p*y-q*x==2*n
                yield p,q,x,y
                x+=u
                y+=v
def code(p,q,x,y):
    return tuple(sorted((p*p+q*q,x*x+y*y,(p-x)**2+(q-y)**2)))
def brute(n):
    v=[(x,y) for x in range(n+1) for y in range(n+1)]
    for (a,b),(c,d),(e,f) in combinations(v,3):
        p,q,x,y=c-a,d-b,e-a,f-b
        if abs(p*y-q*x)==2*n:
            yield code(p,q,x,y)
# From the merged R1 numerical table by @para1lel, PR #297652.
EXPECTED=[0, 0, 2, 4, 9, 10, 25, 22, 38, 49, 56, 56, 111, 71, 119, 141, 153, 126, 249, 166, 244, 299, 279, 244, 463, 288, 361, 489, 517, 373, 677, 436, 626, 719, 620, 665, 1078, 604, 811, 936, 1000, 749, 1444, 842, 1221, 1384, 1173, 1016, 1871, 1261, 1393, 1597, 1566, 1259, 2328, 1566, 2145, 2065, 1790, 1596, 2898, 1662, 2111, 3006, 2507, 2017, 3392, 2048, 2688, 3023, 3137, 2296, 4471, 2388, 2920, 3583, 3497, 3387, 4409, 2842, 4027, 4462, 3575, 3160, 6210, 3435, 4021, 4644, 5043, 3587, 6523, 4362, 5067, 5401, 4805, 4509, 7511, 4242, 5985, 7088, 5980, 4602, 7510, 4838, 6512, 7986]

def full():
    counts=[]
    for n in range(1,106):
        r=Counter(code(*v) for v in ray(n))
        if n<=9:
            assert set(r)==set(brute(n))
        short=[code(p,q,x,y) for p,q,x,y in ray(n)
               if x<p and q<=p and y<=p]
        assert set(short)==set(r) and len(r)==EXPECTED[n]
        counts.append((n,sum(r.values()),len(short),len(r)))
    return counts
if __name__=='__main__':
    print('n,all_rays,oriented_rays,classes')
    for row in full(): print(*row,sep=',')

"""Disjoint coverage counts for the three paper criteria; Python 3.10+."""
def test(b,c):
    r=(3*b*c+b+c)//(b+c+1)
    k=2*b-r; h=k-1; s=r-c; w=b+k
    assert s>=1 and b>=2*k and k>=1 and r*h<=s*w
    if h==0 or s*(w//h)>=r:return 1
    if (s+2)*(w//k)>=r+3:return 2
    x,t=divmod(r,s)
    shortage=(s-t)*max(k*x-w,0)+t*max(k*(x+1)-w,0)
    if 3*(b//k)>=(r+s-1)//s and shortage<=r:return 3
    return 4

def counts(n):
    data=[0]*4
    for b in range(5,n+1):
        for c in range(b+2,2*b-2):
            if b%2 and c==b+2:continue
            data[test(b,c)-1]+=1
    return n,sum(data),data
if __name__=='__main__':
    for n in (12,20,30,40,48,100,160,300,1000):
        print(*counts(n))

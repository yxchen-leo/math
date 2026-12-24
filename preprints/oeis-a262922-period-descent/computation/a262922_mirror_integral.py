"""Screen denominators at a hypothetical reset using backward extrapolation.
The clock is m. A state is (D*lambda, D*(m*lambda - X)).
At distance j the true input satisfies D*X=(m-j)*u+j*u-z.
"""
from math import gcd
def back(R,a,W,D=1,L=30,show=False):
    s={(u,0) for u in range(1,6*D+1) if gcd(u,D)==1 and (R-6)*u<6*D}
    # e=(R-1)*u less than 5*u+6*D
    if not s:return 0,0
    if a%gcd(D,W):return 0,0
    cost=0
    for j in range(1,L+1):
        t=set();m=a-j
        for u,z in s:
            cost+=1
            y,w=u-D,z+(R-j)*D
            def ok(g,delta):
                if not delta:return False
                if m%gcd(g,W):return False
                # g divides X_pre; X_post=(m*u+delta)/D. gcd(X_post,m/g)=1
                if (m*u+delta)%gcd(D,W):return False
                # where W is a multiple of D and g, compute reduced gcd conditions
                r=gcd(m//g,W//(D*g))
                return gcd((m*u+delta)//D,r)==1
            if y>=0 and w<(j-R+6)*y+6*D:
                if (m*y+j*y-w)%D==0 and j*y-w and gcd((m*y+j*y-w)//D,gcd(m,W//D))==1:
                    if y:t.add((y,w))
                    elif w<0:return -j,cost
            for g in range(2,6*D//u+1):
                y,w=u*g,z*g
                if not W%(D*g):
                    poss=ok(g,j*u-z)
                else:
                    # conservative for primes not fully visible in W
                    poss=(m%gcd(W,g)==0 and j*u-z and (m*u+j*u-z)%D==0 and
                          gcd((m*u+j*u-z)//D,gcd(m//gcd(W,g),W//gcd(W,g*D)))==1)
                if w<(j-R+6)*y+6*D and poss:t.add((y,w))
        if show:print(j,sorted(t))
        s=t
        if not s:return j,cost
    return L+1,cost

def stats(R,M,D=1,odd=False,L=30):
    W=M*D
    res={}
    n=0;peak=0;paths=0
    for a in range(0,W,D):
        if odd and a%2==0:continue
        h,c=back(R,a,W,D,L)
        n+=c;peak=max(peak,h)
        if h<0 or h>L:
            paths+=1
            res.setdefault(h,[]).append(a)
    print(R,M,D,n,peak,paths,[(k,len(v),v[:6]) for k,v in res.items()][:6],flush=True)
if __name__=='__main__':
    for R in range(4,9):
        for m in [12,60,120,840,2520]:
            stats(R,m,odd=True)

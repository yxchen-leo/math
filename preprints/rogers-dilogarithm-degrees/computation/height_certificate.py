"""Rational certificate for the height inequalities in the two-term Rogers problem.
Python 3.10+, standard library. Every comparison uses integers.
"""
from functools import lru_cache
from math import lcm
from time import monotonic

# Each row is (c1,c2,c3,c4) in units of 1/10000. The first column
# of CASES is 1400*h_max. The second is 4*q_max.
CASES = [
    (200,1,[(-2844,2511,4035,0),(-4690,1761,3179,1534),
            (-4776,152,1600,2775),(-4342,-1278,0,3365)]),
    (119,32,[(-4015,2057,3162,401),(-4487,1146,2237,1410),
             (-4525,187,1383,2032),(-4027,-1035,376,2403)])
]
S=10**12
W=lcm(16,10000,192)
N=12

def log_unit(a,b):
    """Enclose S*log(a/b) for 1<=a/b<=2 using atanh and a geometric tail."""
    assert b<=a<=2*b
    x,y=a-b,a+b
    X,Y=x*x,y*y
    r,s=2*S*x,y
    val=0
    for j in range(N):
        val+=r//((2*j+1)*s)
        r,s=r*X,s*Y
    tail=r*Y//((2*N+1)*s*(Y-X))+1
    return val,val+N+tail

L2,U2=log_unit(2,1)

@lru_cache(maxsize=50000)
def log_bound(a,b):
    """Lower and upper integer bounds for S*log(a/b). None means -infinity."""
    assert a>=0 and b>0
    if a==0:return None,None
    k=a.bit_length()-b.bit_length()
    n,d=a<<max(0,-k),b<<max(0,k)
    if n<d:
        k-=1
        n*=2
    l,u=log_unit(n,d)
    return l+min(k*L2,k*U2),u+max(k*L2,k*U2)

def square(a,b):
    assert a<=b
    return (0 if a<=0<=b else min(a*a,b*b),max(a*a,b*b))

def upperpoly(c,t,T,h,H,D):
    """Upper bound for S*log|c0+c1*w+c2*w^2|^2 on w=([t,T]+i[h,H])/D."""
    a,b,e=c
    x=a*D*D
    y,z=b*t*D,b*T*D
    j,k=e*(t*t-H*H),e*(T*T-h*h)
    re=square(x+min(y,z)+min(j,k),x+max(y,z)+max(j,k))[1]
    im=H*H*max((b*D+2*e*t)**2,(b*D+2*e*T)**2)
    return log_bound(re+im,D**4)[1]

def lin(P,Q,s=1):
    return tuple(a+s*b for a,b in zip(P,Q))

def prod(P,Q):
    a,b=P
    c,d=Q
    return a*c,a*d+b*c,b*d

def vec(P):
    a,b=P
    key=(abs(a),abs(b))
    if key==(1,1):assert a==-b
    return {(1,0):(0,0),(0,1):(1,0),(1,1):(0,1)}[key]

def mul(n,v):
    return tuple(n*x for x in v)

def parameters(P,Q,q,j,row):
    # x=P/Q, Q in {1,w,1-w,w-1}. The two log coordinates are
    # log|w| and log|1-w|. The local maximum is -log|Q|.
    r=vec(Q)
    u=lin(vec(P),r,-1)
    v=lin(vec(lin(Q,P,-1)),r,-1)
    F=lin(P,Q)+(0,)
    G=lin(lin(prod(P,P),prod(P,Q)),prod(Q,Q),-1)
    a,b,c,d=mul(W//10000,row)
    assert c>=0 and d>=0
    common=lin(lin(mul(-a,u),mul(-b,v)),mul(q*(W//192)+c+2*d,r))
    # Replacing absolute value by either signed form or zero gives
    # a lower bound. The same choice has to work at BOTH endpoints.
    opts=[]
    for sign in (0,1,-1):
        terms=[]
        for i in (j,j+1):
            terms.append(lin(common,mul(sign*(W//16),lin(mul(8,u),mul(-i,v)))))
        opts.append(terms)
    return F,G,c,d,opts

def prove(params,hmax):
    F,G,c,d,opts=params
    count=skip=depth=0
    best=None
    stack=[(0,700,0,hmax,1400,0)]
    while stack:
        t,T,h,H,D,k=stack.pop()
        depth=max(depth,k)
        if (D-T)**2+h*h>D*D:
            skip+=1
            continue
        # All logs below are of squared magnitudes, scaled by S.
        x=(log_bound(t*t+h*h,D*D)[0],log_bound(T*T+H*H,D*D)[1])
        y=(log_bound((D-T)**2+h*h,D*D)[0],log_bound(min(D*D,(D-t)**2+H*H),D*D)[1])
        rhs=2*(W//48)*U2
        if c:rhs+=c*upperpoly(F,t,T,h,H,D)
        if d:rhs+=d*upperpoly(G,t,T,h,H,D)
        for both in opts:
            lows=[]
            for a,b in both:
                if a>0 and x[0] is None:break
                m=a*x[0 if a>0 else 1]+b*y[0 if b>0 else 1]-rhs
                if m<=0:break
                lows.append(m)
            else:
                count+=1
                best=min(lows+[best]) if best is not None else min(lows)
                break
        else:
            if k>=30:raise ArithmeticError((params,t,T,h,H,D))
            for a,b in ((2*t,t+T),(t+T,2*T)):
                for p,r in ((2*h,h+H),(h+H,2*H)):
                    stack.append((a,b,p,r,2*D,k+1))
    assert best is not None and best>0
    return count,skip,depth,best

def verify():
    A=(0,1)
    B=(1,-1)
    C=(1,0)
    pairs=[(A,C),(B,C),(C,A),(C,B),(A,(-1,1)),((-1,1),A)]
    cases=0
    start=monotonic()
    for h,q,rows in CASES:
        for j,row in enumerate(rows):
            out=[prove(parameters(P,Q,q,j,row),h) for P,Q in pairs]
            cases+=len(out)
            print('h*1400',h,'4q',q,'8lambda in',j,j+1,'accepted',sum(r[0] for r in out),
                  'skipped',sum(r[1] for r in out),'max depth',max(r[2] for r in out),
                  'min numerator',min(r[3] for r in out),flush=True)
    print('passed',cases,'domains. Margin denominator',2*S*W,'seconds',round(monotonic()-start,2))
    assert cases==48

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O.')
    verify()

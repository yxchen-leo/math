"""Independent bound on -pq H'' for the ordinary binomial law.

Substitute p=X/(2+2X). Multiply by (2+2X)^m and bound logs from
above by the independent power-series routine. Check every coefficient.
"""
from math import comb
from second_curvature import log_bounds,SCALE
import json
if not __debug__:raise SystemExit('Run without -O')


def audit(m,num,den):
    # m - pq*m*(m-1)*E[log(1+1/(Y+1))+log(1+1/(m-1-Y))]
    # where Y ~ Bin(m-2,p). Break [0,1/2] into equal intervals if needed.
    def poly(k,l,r,D):
        # Coefficients in (l + r X)^k (D-l + (D-r)X)^(m-k).
        v=[1]
        for a,b in [(l,r)]*k+[(D-l,D-r)]*(m-k):
            v=[a*x+b*y for x,y in zip(v+[0],[0]+v)]
        return v
    D=2
    while D<=2048:
        scores=[]
        for l in range(D//2):
            v=[(m*den-num)*SCALE*D**m*comb(m,i) for i in range(m+1)]
            for k in range(m-1):
                s=log_bounds(k+2,k+1)[1]+log_bounds(m-k,m-1-k)[1]
                for j,z in enumerate(poly(k+1,l,l+1,D)):
                    v[j]-=den*m*(m-1)*comb(m-2,k)*s*z
            scores.append(min(v))
        if min(scores)>0:
            return dict(m=m,bound=[num,den],denominator=D,minimum_positive_coefficient=min(scores))
        D*=2
    raise ArithmeticError(m)


if __name__=='__main__':
    print(json.dumps([audit(m,*((6,5) if m<7 else (23,20))) for m in range(2,8)],indent=2))

from a262922_small_proof import *
def scan(r,h,w=1,positive=True,prev=False):
    if not prev:S={(b+sign*(1<<k),p) for b in (0,r*w) for sign in (-1,1)
       for k in range(w.bit_length()+8) for p in (0,1)}
    else:S={(y,p) for y in range(-425*w,512*w+1) for p in (0,1)}
    if not positive:
        for k in range(4,65):
            S={(y,p) for y in range((1-6*(7+k))*w,1) for p in (0,1)}
            sn=0
            for i in range(-k,0):
                S=prop(r,i,h,S,w)
                sn+=len(S)
                if not S:break
            if not S:return k,sn
        return 1000,10000
    c=0
    for i in range(1,260):
        c+=len(S)
        S=prop(r,i,h,S,w)
        if not S:return i,c
    return 1000,c
def prop(r,i,h,S,w):
    m=odd(i)
    v=two(h+i) if h+i else 2**20
    out=set()
    for y,p in S:
        g=gcd(y,m)
        if v==1 or p:
            if g==1:
                out.add((y+w*(r+i),(p+i+1+r)%2))
            else:
                out.add((y//g,p))
        else:
            t=2
            while t<=v and y%t==0:
                z=y//(t*g)
                out.add((z,1))
                if t==v:
                    out.add((z,0))
                t*=2
    return out
if __name__=='__main__':
    for r in range(4,9):
        print(r,sorted([(*scan(r,h),h) for h in range(1,129,2)])[:6],flush=True)
        print(r,sorted([(*scan(r,h,positive=False),h) for h in range(1,129,2)])[:6],flush=True)

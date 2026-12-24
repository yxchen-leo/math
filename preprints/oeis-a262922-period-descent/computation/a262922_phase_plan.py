"""Exact-integer pre-search only. All final cases are checked independently in Lean."""
from functools import lru_cache
from a262922_phase_full import advance,bound

def stats(R,h,L=255,max_nodes=400000):
    if R<18 or R%2 or not (h%2 and 1<=h<=R-8): raise ValueError
    b=-h
    visits=0
    class Fail(Exception):pass
    @lru_cache(None)
    def path(i,y,q,p):
        nonlocal visits
        if i>L or ((1<<(R-7))*y<6*q*i and (b+i)*y%(2*q)==(q*i*p)%(2*q)):raise Fail
        visits+=1
        if visits>max_nodes:raise Fail
        depth,n=i,1
        for z,d,u,g in advance(R,b,i,y,q,p):
            if d>bound(b,i+1):continue
            a,c=path(i+1,z,d,u)
            depth=max(depth,a)
            n+=c
        return depth,n
    try:
        trials=[path(1,x,1,p) for k in range((6*R+15).bit_length()) for x in (1<<k,R+(1<<k)) for p in (0,1)]
    except Fail:
        return
    return visits,max(d for d,n in trials),sum(n for d,n in trials),h,trials
if __name__=='__main__':
    from sys import argv
    for R in map(int,argv[1:]):
        opt=[s for h in range(1,min(R-7,32),2) if (s:=stats(R,h))]
        print(R,[x[:4] for x in sorted(opt)[:5]],flush=True)
        if opt:
            print([n for d,n in min(opt)[4]],flush=True)

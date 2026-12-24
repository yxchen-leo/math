"""Symmetry and single bad triangle witnesses for triangular minimality."""
from twinsel import *
@cache
def one_conflict(g):
    es=edges(g)
    e=len(es)
    out=[0]*e
    for p in range(1<<len(g)):
        extra=[]
        for i,(x,y) in enumerate(es):
            a,b=p>>x&1,p>>y&1
            if a==b:extra.append((i,(word(e)^blue(e,i)) if a else blue(e,i)))
        for i,v in extra:
            z=v
            for j,w in extra:
                if i!=j:z &= ~w
            out[i]|=z
    return out

def analyze(t,k,mode=0):
    from bubble import valid
    for a,g in enumerate(classes(9)):
        if sum(map(int.bit_count,g))!=t:continue
        ok=[]
        for w in weights(len(g),k):
            if any(z.bit_count()>h+4 for z,h in zip(g,w)):continue
            if not easy(g,w) or not valid(g,w):continue
            A=fast(g,w,mode,show=True)
            if not A:continue
            if all(z&A[0] for z in one_conflict(g)):
                ok.append((w,A[0].bit_count()))
        if ok:print(a,len(ok),ok[:2],flush=True)
        works.cache_clear()
if __name__=='__main__':
    import sys
    analyze(*map(int,sys.argv[1:]))

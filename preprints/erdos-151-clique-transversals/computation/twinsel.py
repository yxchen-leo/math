"""Two simultaneous protected positions imposed at a degree-four port."""
from arcfast import *
from bubble import works

def easy(g,w):
    for i in range(len(g)):
        if w[i]:continue
        d=g[i].bit_count()
        if d>=5:return False
        if d==4 and sum(works(g,w,i,y,1<<y) for y in bits(g[i]))<2:return False
    return True

def scan9(t,k,mode,full=False):
    o=s=good=0
    for a,g in enumerate(classes(9)):
        if sum(map(int.bit_count,g))!=t:continue
        ok=[]
        for w in weights(len(g),k):
            if any(z.bit_count()>h+4 for z,h in zip(g,w)):continue
            o+=1
            if not easy(g,w):continue
            s+=1
            if full:
                from bubble import valid
                if not valid(g,w):continue
            if fast(g,w,mode):ok.append(w)
        good+=len(ok)
        if ok:print(a,len(ok),ok[:1],flush=True)
        works.cache_clear()
    print(t,k,mode,full,o,s,good,flush=True)
if __name__=='__main__':
    import sys
    scan9(*map(int,sys.argv[1:]))

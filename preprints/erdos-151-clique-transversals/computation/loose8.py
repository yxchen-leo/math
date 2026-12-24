from strongarc import *
from arcfast import *
from bubble import works
from peel import rigid_cases
from itertools import permutations
from collections import Counter
def port_lists(g,w,mode=0):
    ll={}
    for x,u in enumerate(w):
        if u:continue
        seq=[]
        for b,h in enumerate(G8):
            for i,m in enumerate(h):
                if m.bit_count()!=g[x].bit_count():continue
                for pp in permutations(bits(m)):
                    phi=dict(zip(pp,bits(g[x])))
                    if any(h[t].bit_count()>4 or (h[t].bit_count()==4 and w[y]==0) for t,y in phi.items()):continue
                    if mode>=1 and not all(works(g,w,x,phi[y],sum(1<<phi[z] for z in bits(r))) for y,r in rigid_cases(b,i)):continue
                    if mode>=2:
                        from peel import compatible
                        if not compatible(g,x,h,i,pp):continue
                    seq.append((b,i,pp))
        if not seq:return None
        ll[x]=tuple(seq)
    return ll
def simpleplus(g,w,mode):
    if len(g)==9 and any(x.bit_count()==5 and y<=1 for x,y in zip(g,w)):return None
    ports0=port_lists(g,w,mode)
    if not ports0:return None
    return possible_strong(g,w,ports0)
if __name__=='__main__':
    import sys
    mode,n,t,k=map(int,sys.argv[1:])
    report=Counter()
    with open('weak%d_%d_%d_0.jsonl'%(n,t,k)) as f:
        for line in f:
            a,w=json.loads(line)
            p=simpleplus(classes(n)[a],tuple(w),mode)
            if p:
                report[a]+=1
                print(a,w,[(x,sorted({b for b,i,q in p[x]})) for x in p],flush=True)
    print(n,t,k,report,flush=True)

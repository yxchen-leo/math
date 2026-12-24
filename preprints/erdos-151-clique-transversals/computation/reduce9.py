from hinge9 import *
def superfile(m,p,start=0,step=1):
    T=monotonic()
    stats=Counter()
    Z=Counter()
    with open('joint%d_%d_%d.jsonl'%(m,p,start),'w')as out:
        for i,(g,d,C,S,v) in enumerate(map(json.loads,open('room4_%d.jsonl'%m))):
            if i%step!=start or S<p:continue
            stats['pre']+=1
            g=tuple(g)
            if not maximal(g,4,p-337-4*m,C):continue
            stats['rows']+=1
            V=supercheck(g,d,C,p)
            if not V:continue
            stats['super']+=1
            forms=sorted({tuple(u[2])for u in V})
            Z.update(forms)
            print(json.dumps([g,d,C,forms]),file=out,flush=True)
            if stats['super']%10==0:print('prog',m,p,i,stats,round(monotonic()-T),flush=True)
    print('final',m,p,stats,round(monotonic()-T,2),Z,flush=True)
if __name__=='__main__':
    import sys
    for s in sys.argv[1:]:superfile(*map(int,s.split(',')))

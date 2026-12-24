from seed67 import *
import json
from losscheck import cuts
def gen(n=11,t=34,k=8):
    T=monotonic()
    C=Counter()
    chosen=[]
    for g in order(n,t,k):
        C['raw']+=1
        if not cuts(g):continue
        C['mincut']+=1
        if not bad(g):continue
        C['blocked']+=1
        chosen.append(g)
    print('ready',n,t,k,C,round(monotonic()-T,2),flush=True)
    json.dump(chosen,open('sets%d-%d.json'%(n,t),'w'))
if __name__=='__main__':
    import sys
    n=int(sys.argv[1])
    for t in map(int,sys.argv[2:]):
        gen(n,t,{11:42,10:42,12:38}[n]-t)

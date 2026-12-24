from rimplus import *
import sys
from pathlib import Path
def solvefilter(t,k):
 n=9
 raw=shortlist(n,t,k)
 label='types%d_%d_%d.jsonl'%(n,t,k)
 with open(label,'w') as dst:
    for a,W in raw.items():
        g=classes(9)[a]
        count=0
        for w in W:
            if any(c.bit_count()==5 and v<2 for c,v in zip(g,w)): continue
            p=propagate(g,w)
            if not p:continue
            row=(a,w,{x:sorted({(b,i,q) for b,i,q in p[x]}) for x in p})
            dst.write(json.dumps(row)+'\n');dst.flush()
            count+=1
        print('survive',a,count,len(W),flush=True)
if __name__=='__main__':solvefilter(*map(int,sys.argv[1:]))

"""Enumerate only relevant links with eleven vertices."""
from links import graphs,canonical,bad,bits,independent
from itertools import combinations_with_replacement
from collections import Counter
from pathlib import Path
import json

def generate(t,bonus):
    out=set()
    for d in range(4,min(7,4+bonus)+1):
        a=10-d
        match=Counter()
        for Y in graphs(a):
            e=sum(map(int.bit_count,Y))//2
            if e<2:continue
            dest=t//2-e-d
            if dest<d:continue
            opts=[m for m in range(1,1<<a) if independent(Y,m) and m.bit_count()+1<=d]
            for P in combinations_with_replacement(opts,d):
                if sum(map(int.bit_count,P))!=dest:continue
                ds=[Y[i].bit_count()+sum(x>>i&1 for x in P) for i in range(a)]
                if min(ds)<2 or max(ds)>d or sum(max(0,x-4) for x in ds)+sum(max(0,m.bit_count()-3) for m in P)+d-4>bonus:continue
                match['raw']+=1
                z=tuple(Y[i]+sum((p>>i&1)<<(a+j) for j,p in enumerate(P)) for i in range(a))+tuple(p|1024 for p in P)+(((1<<d)-1)<<a,)
                g=canonical(z)
                out.add(g)
        print(t,d,match,len(out),flush=True)
    ready=[g for g in sorted(out) if bad(g)]
    print(t,'ready',len(ready),flush=True)
    Path('links11_%d.json'%t).write_text(json.dumps(ready))
    return ready

if __name__=='__main__':
    generate(36,1)
    generate(34,3)

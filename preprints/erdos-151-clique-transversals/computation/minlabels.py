from verify67eleven import *
from room11 import readlinks
import json
def labels(n,t,K):
    L=[g for g in readlinks(n) if sum(v.bit_count() for v in g)==t]
    lib,eight=startup()
    out={};count=Counter()
    for k in K:
        R=evaluate(lib,n,L,k,0)
        Z={}
        for j,T in R.items():
            g=L[j];B=blocked(g)
            E=essential(g,B)
            for i in T:
                w=decode(n,i)
                if any(n==8+v and n<=9 and g[y].bit_count()==n-4 for y,v in enumerate(w)):continue
                if not pass_pair(g,w,E):continue
                if not precise(g,w,[x for x,b in enumerate(w)if not b],eight):continue
                Z.setdefault(j,[]).append(i)
                count[k]+=1
        out[k]=Z
        print('partial',n,t,k,len(Z),count[k],flush=True)
        if n>=10 and count[k]>40000:break
    json.dump(out,open('minlabels%d-%d.json'%(n,t),'w'))
if __name__=='__main__':
    for m in sys.argv[1:]:
        n,t,a,b=map(int,m.split(','))
        labels(n,t,range(a,b+1))

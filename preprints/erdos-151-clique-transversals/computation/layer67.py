from fiber67 import *
from only11 import pass_pair,essential
def lens(n,t,k):
    L,A=loadgroup(n,t,k)
    T=monotonic()
    D=Counter();R={}
    for j,X in A.items():
        g=L[j];m=init(g)
        E=essential(g,p.blocked(g))
        for i in X:
            w=decode(n,i)
            D[0]+=1
            if not pass_pair(g,w,E):continue
            D[1]+=1
            if filter1(g,w,cycles=4,depth=2)==0:continue
            D[2]+=1
            if filter1(g,w,cycles=10)==0:continue
            D[3]+=1
            if guard(g,w) is None:continue
            D[4]+=1
            R.setdefault(j,[]).append(i)
        if j%10==0:print('progress',n,t,k,j,m,D,len(saved),round(monotonic()-T,1),flush=True)
    print('filtered',n,t,k,D,len(saved),len(R),round(monotonic()-T,2),flush=True)
    json.dump(R,open('layer%d-%d-%d.json'%(n,t,k),'w'))
if __name__=='__main__':
    for arg in sys.argv[1:]:lens(*map(int,arg.split(',')))

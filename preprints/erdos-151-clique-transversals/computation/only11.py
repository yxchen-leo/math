from pengine67 import *
import verify69 as p
from guard10 import guard
def essential(g,B):
    edges=pairs(g)
    e=len(edges)
    return [(x,y) for i,(x,y) in enumerate(edges) if not (B & (B>>(1<<i)) & col(e,i,0))]
def pass_pair(g,w,L):
    for x,y in L:
        gone=0
        while True:
            old=gone
            for i,N in enumerate(g):
                if i!=x and i!=y and (N&gone).bit_count()>=w[i]:gone|=1<<i
            if old==gone:break
        if 12+w[x]+w[y]-(g[x]&gone).bit_count()-(g[y]&gone).bit_count()<10:return False
    return True
def test(n,t,k):
    G=list(map(tuple,json.load(open('sets%d-%d.json'%(n,t)))))
    R=json.load(open('peel%d-%d-%d.json'%(n,t,k)))
    out={}
    D=Counter()
    T=monotonic()
    for j,X in R.items():
        g=G[int(j)];B=blocked(g);E=essential(g,B)
        for idx in X:
            w=decode(n,idx)
            D[0]+=1
            if not pass_pair(g,w,E):continue
            D[1]+=1
            if guard(g,w) is None:continue
            D[2]+=1
            out.setdefault(j,[]).append(idx)
        if int(j)%200==0:print('progress',j,D,round(monotonic()-T,1),flush=True)
    print(n,t,k,D,len(out),round(monotonic()-T,1),flush=True)
    json.dump(out,open('last%d-%d-%d.json'%(n,t,k),'w'))
if __name__=='__main__':
    for a in sys.argv[1:]:test(*map(int,a.split(',')))

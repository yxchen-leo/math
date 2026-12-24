from dis9 import *
def axis(c,a,b):return (c-2)*4+2*a+b
def turn(e):return e-e%4+(e%2)*2+(e%4)//2
def roles(g,H):
    return tuple(axis(r.bit_count(),touch(g,i)[0],(H>>i)&1) for i,r in enumerate(g))
def star(g,H):
    return tuple(sorted(tuple(sorted((K[x],K[y]))) for x,y in pairs(g))) if (K:=roles(g,H)) else ()
def tries():
    W=[]
    for u,v,w in product(range(12),repeat=3):
        # directed xy,yz,zx
        p=tuple(sorted(tuple(sorted(a)) for a in ((u,turn(w)),(v,turn(u)),(w,turn(v)))))
        if p not in W:W.append(p)
    return W
def snapshots(file='flow9.json'):
    seen={}
    for j,g in enumerate(ALL):
        a,b=supply(g)[3:]
        n=len(g)
        for H in masks(g):
            T=star(g,H)
            for M in goodM(g,H):
                m,k=feature(g,H,M)[3:]
                seen.setdefault((T,m-a,k-b,n),(j,H,M))
    data=list((j,H,M,n,T,a,b) for (T,a,b,n),(j,H,M) in seen.items())
    json.dump(data,open(file,'w'))
    print('states',len(data),'triangles',len(tries()),flush=True)
def solve(file='flow9.json'):
    from scipy.optimize import linprog
    import numpy as np
    D=json.load(open(file))
    Tr=tries()
    idx={x:i for i,x in enumerate(combinations_with_replacement(range(12),2))}
    A=np.zeros((len(idx)+1,len(D)+len(Tr)));B=np.zeros((2,A.shape[1]));c=np.zeros(A.shape[1])
    for k,(j,H,M,n,T,a,b) in enumerate(D):
        for p in T:A[idx[tuple(p)],k]+=1
        A[-1,k]=1
        B[:,k]=a,b
        c[k]=3*n-2*len(T)
    for k,t in enumerate(Tr):
        for p in t:A[idx[p],k+len(D)]-=1
    b=np.zeros(A.shape[0]);b[-1]=1
    r=linprog(c,B,[0,0],A,b,method='highs')
    print(len(D),r.message,r.fun)
    if not r.success:return
    for k,y in enumerate(r.x[:len(D)]):
        if y<1e-6:continue
        j,H,M,n,T,u,v=D[k]
        print(j,tuple(bits(H)),tuple(bits(M)),u,v,round(y,6),flush=True)
if __name__=='__main__':
    if 'solve' in sys.argv:solve()
    else:snapshots()

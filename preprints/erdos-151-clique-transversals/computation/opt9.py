from flow9 import *
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix,coo_matrix
def analyze(file,verbose=True,select=0):
    D,domains=json.load(open(file))
    Tr=tries()
    idx={x:i for i,x in enumerate(combinations_with_replacement(range(12),2))}
    n0=len(idx)+1
    names={tuple(z):i for i,z in enumerate(sorted({tuple(x) for M in domains for x in M}))}
    vec=[]
    beta=np.zeros(len(D)+len(Tr))
    eps=[]
    for k,(a,H,M,n,T,u,v,P) in enumerate(D):
        beta[k]=3*n-2*len(T)
        for p in T:vec.append((idx[tuple(p)],k,1))
        vec.append((len(idx),k,1))
        eps.append((0,k,u));eps.append((1,k,v))
        for x,L in enumerate(P):
            vec.append((n0+L,k,-1))
            vec.append((n0+len(domains)+names[a,x,(H>>x)&1],k,1))
    for k,t in enumerate(Tr):
        for p in t:vec.append((idx[p],k+len(D),-1))
    p0=len(beta)
    for i,P in enumerate(domains):
        for e in P:
            vec.append((n0+i,p0,1))
            vec.append((n0+len(domains)+names[tuple(e)],p0,-1))
            p0+=1
    beta=np.pad(beta,(0,p0-len(beta)))
    def mat(L,h):
        i,j,v=zip(*L)
        return coo_matrix((v,(i,j)),shape=(h,p0)).tocsr()
    A=mat(vec,n0+len(domains)+len(names))
    B=mat(eps,2)
    d=np.zeros(A.shape[0]);d[len(idx)]=1
    print('LP',A.shape,A.nnz,flush=True)
    r=linprog(beta,B,[0,0],A,d,method='highs')
    print(len(D),r.message,r.fun)
    if not r.success:return
    C=Counter()
    for k,y in enumerate(r.x[:len(D)]):
        if y<1e-6:continue
        j,H,M,n,T,u,v,P=D[k]
        C[j]+=y
        if verbose:print(j,tuple(bits(H)),tuple(bits(M)),u,v,round(y,6),flush=True)
    print('weights',dict((t,round(v,4))for t,v in C.items()))
    return r,A,B,beta
if __name__=='__main__':analyze('edge9.json')

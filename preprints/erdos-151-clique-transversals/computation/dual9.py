from flow9 import *
import numpy as np
from scipy.optimize import linprog,LinearConstraint,Bounds,milp

def matrix(file,code=0,pot=False):
    D=json.load(open(file))
    Tr=tries()
    index=list(combinations_with_replacement(range(12),2))
    if code>=1:
        # Drop a triple when at some vertex it sees two incoming hard
        # edges and the third side has multiplicity two, or one hard.
        def ok(t):
            seen2=sum(int(y<4) for x in t for y in x)//2
            return not any(((a&1) or (b&1)) and (a<4)+(b<4)<seen2 for a,b in t)
        Tr=[t for t in Tr if ok(t)]
    if code>=2:
        available={tuple(q) for a,H,M,n,T,m,k in D for q in T}
        Tr=[t for t in Tr if all(q in available for q in t)]
    K=index+['M3','M4']+(['loss'] if pot else [])
    terms={}
    cases=[]
    rhs=[]
    for a,H,M,n,T,m,k in D:
        row=Counter(tuple(x)for x in T)
        row['M3']=m;row['M4']=k;row['loss']=3*n-2*len(T)
        values=tuple(row[p] for p in K)
        if values in terms:continue
        terms[values]=(a,H,M)
        cases.append(values);rhs.append(1)
    cnt=len(cases)
    for t in Tr:
        row=Counter(t)
        cases.append(tuple(-row[p] for p in K))
        rhs.append(0)
    return K,np.array(cases),np.array(rhs),terms

def find(file,code=0,pot=False,integer=False,trace=False):
    K,C,b,terms=matrix(file,code,pot)
    n=len(K);l=len(terms)
    A=np.vstack([np.hstack([C,-C[:,:78]]),np.zeros((0,n+78))])
    if not integer:
        res=linprog(np.ones(n+78),-A,-b,bounds=(0,None),method='highs')
    else:
        res=milp(np.ones(n+78),integrality=1,bounds=Bounds(0,np.inf),constraints=LinearConstraint(A,b,np.inf),
               options={'time_limit':20})
    print(file,code,pot,l,len(C)-l,res.fun,flush=True)
    if res.x is None:return
    z=res.x[:n].copy()
    z[:78]-=res.x[n:]
    if trace:
        print([(k,round(y,3))for k,y in zip(K,z) if abs(y)>1e-6],flush=True)
        print('tight',Counter(t[0] for x,t in zip(C[:l]@z,terms.values()) if abs(x-1)<1e-6),flush=True)
    return K,z
if __name__=='__main__':
    for name in sys.argv[1:]:
        for code in [0,1,2]:
            for pot in (False,True):
                find(name,code,pot)

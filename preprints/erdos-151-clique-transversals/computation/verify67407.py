"""11-vertex extension by an edge with different targets, potential 407 or 408."""
from itertools import combinations_with_replacement
from collections import Counter

# Entries are (12-u, g, a, q). Values below count edges, not half edges.
S=(2,2,3,0)
Q=(2,2,2,2)
T=(3,2,2,1)
def screen(loss):
    D=Counter()
    for U in range(loss+1):
        f=11-U
        need=7*f-12
        R=[8,5,2,0]
        L=[(12-2*g-2*a-q,g,a,q) for a in range(4)
            for g in range(min(a,2)+1) for q in range(1+min(R[a],(3-a)*(U-1)))]
        for arr in combinations_with_replacement(sorted(L),U):
            left=2*loss-sum(y[0] for y in arr)
            if left<0 or left%2:continue
            active=[3-a for d,g,a,q in arr if q]
            if any(q>sum(min(z,3-a) for z in active)-(3-a) for d,g,a,q in arr if q):continue
            n2=sum(q==2 and a==2 for d,g,a,q in arr)
            if n2 and len(active)<3:continue
            if n2 and len(active)==3 and (n2>=2 or sum(q for d,g,a,q in arr)>4):continue
            ns=arr.count(S)
            nq=arr.count(Q)
            nt=arr.count(T)
            for shared in range(ns//2+1):
                miss=U-ns+shared-(nq+1)//2
                extras=sum(4*(a-g)+q for d,g,a,q in arr)//2-4*shared
                high=left//2*5
                singles=sum(3*max(0,R[a]-q-1) for d,g,a,q in arr)
                have=(2+miss)*f+extras+high+singles
                if miss>2:
                    assert miss==3 and nt==2 and nq in (0,2)
                    # Reserve the sole column at a T. At least one Q remains
                    # available if there are two Q's. At most one single at T.
                    have-=f-3
                    miss-=1
                    D['priority']+=1
                if nq==4:
                    assert all(z in (S,Q) for z in arr)
                    # The 4-cycle on Q's has a neighbour outside it.
                    have-=1 # compare against need+1
                    D['cycle']+=1
                assert miss<=2 and have<need,(arr,shared,have,need)
                D['pass']+=1
    print('potential',412-loss,dict(D))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    screen(4);screen(5)
    print('complete')

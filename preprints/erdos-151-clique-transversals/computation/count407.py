from itertools import combinations_with_replacement
from collections import Counter
def screen(loss=5):
    D=Counter();E={}
    for U in range(loss+1):
        f=11-U
        need=7*f-12
        L=[(12-2*g-2*a-q,g,a,q)for a in range(4)for g in range(min(a,2)+1)for q in range(1+min([8,5,2,0][a],(3-a)*(U-1)))]
        for arr in combinations_with_replacement(sorted(L),U):
            left=2*loss-sum(y[0]for y in arr)
            if left<0 or left%2:continue
            Q=[3-a for d,g,a,q in arr if q]
            if any(q>sum(min(z,3-a)for z in Q)-(3-a)for d,g,a,q in arr if q):continue
            if any(q==2 and a==2 and len(Q)<3 for d,g,a,q in arr):continue
            if sum(a==2 and q==2 for d,g,a,q in arr)>0 and len(Q)==3:
                if sum(q==2 and a==2 for d,g,a,q in arr)>=2:continue
                if sum(q for d,g,a,q in arr)>4:continue
            ns=sum(d==2 and q==0 for d,g,a,q in arr)
            nq=sum(d==2 and q>0 for d,g,a,q in arr)
            for shared in range(ns//2+1):
                miss=U-ns+shared-(nq+1)//2
                extras=sum((a-g)*2+q/2 for d,g,a,q in arr)-4*shared
                high=left//2*5
                singles=sum(3*max(0,[8,5,2,0][a]-q-1)for d,g,a,q in arr)
                have=(2+miss)*f+int(extras)+high+singles
                key=(U,ns,nq,shared,miss);D[key]+=1
                E[key]=max(E.get(key,(-999,)),(have-need,need,have,arr,high,extras,singles))
    for k,v in E.items():
        if k[-1]>2 or v[0]>=0:print(loss,k,D[k],v)
    print('checks',sum(D.values()),max(v[0]for v in E.values()))
if __name__=='__main__':screen(5);screen(4)

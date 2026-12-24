from row67 import *
def test(g,a,b,c=0):
    m=len(g);d=sum(map(int.bit_count,g));mx=3*m-d;F=(1<<m)-1
    d0=tuple(map(int.bit_count,g))
    def types(t,lim):
        return set((v,F^union(W))for v,W in enumeratecolumns(g,3,t,lim))
    base=a*(m-4)
    W=types(4,mx-base+m-4)
    U=types(3,mx-base)
    S={(d0,(c,)*m,0)}
    for j in range(a+b):
       P=set()
       for z,r,tot in S:
        for row,h in W if j<a else U:
            if sum(row)>mx-sum(z)+d-max(0,a-j-1)*(m-4):continue
            q=tuple(u+v for u,v in zip(z,row))
            if max(q)>3:continue
            P.add((q,tuple(u+(h>>i&1) for i,u in enumerate(r)),tot+(sum(row)if j<a else 0)))
       S=P
    Bs=[i for i,n in independent_rows(g)if n<=3]
    out=Counter();rare=defaultdict(list)
    for z,u,tot in S:
        missing=sum((x==3 and u[i]<=1)<<i for i,x in enumerate(z))
        need=[i for i,q in enumerate(z) if q+10-u[i]<=8] # if all J edges bare
        for B in Bs:
            if missing&~dom(g,B):continue
            A=sum((z[i]+10-u[i]+(B>>i&1)<=8)<<i for i in range(m))
            # If all vertices in A have some incident bare edge, f=0 elsewhere so their J links all bare
            if A and any(g[i]&A for i in bits(A)):
                pass
            out[tot,sum(z)-tot-d,A]+=1
            if A:rare[A].append((z,u,tot,B))
    print(tuple(g),a,b,len(S),out,flush=True)
    if rare:print('samples',[(k,t[0]) for k,t in rare.items()][:5],flush=True)
if __name__=='__main__':
 for g in [(0,16,8,4,2),(16,16,8,4,3)]:
    test(g,7,3);test(g,7,2,1);test(g,8,1,1);test(g,8,0,2)
 test((32,16,8,4,2,1),6,2,2)

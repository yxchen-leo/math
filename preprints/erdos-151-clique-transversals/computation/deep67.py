from pair67 import *
def stat(m):
    D=json.load(open("star"+str(m)+".json"))
    M=defaultdict(Counter)
    Slist=[]
    for g,d,C,S in D:
        g=tuple(g)
        s=274+4*len(g)+cap(4,C,4*len(g)-d)[0]
        if s<383:continue
        for i,V in S:
            p=sum(map(int.bit_count,V))
            e=(d-p-8)//2-m
            if m==5 and p>8:continue
            if m==5 and e>3:continue
            if m==6 and e>3:continue
            if m<=4 and e>1:continue
            if m>=7:continue
            u,v,q=C[2:]
            room=4*len(g)-d
            def width(k,n):
                for K in range(k,min(room,k+4)+1):
                    A=Counter()
                    for v,t in enumeratecolumns(g,4,n,K):
                        if any(a>>i&1 for a in t):continue
                        E=sum(v[a]for a in bits(g[i]))
                        A[sum(v)-E,E]+=1
                    if A:return K,A
                return 99,{}
            w,f=width(v,4)
            M[p,e][u,v,w,q,s]+=1
            Slist.append([g,d,i,p,e,w,C])
    for k,v in sorted(M.items()):
        print(m,k,sorted(v.items()),flush=True)
    json.dump(Slist,open("deep"+str(m)+".json","w"))
if __name__=='__main__':
    import sys
    for m in sys.argv[1:]:stat(int(m))

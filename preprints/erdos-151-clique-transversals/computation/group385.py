from fast385 import *
def refine(path,d=5,small=4,cc=5):
    out=path[:-6]+f'r{d}{small}{cc}.jsonl';start=monotonic();D=Counter();Z=Counter()
    with open(out,'w') as f:
        for i,j,g,C,V in map(json.loads,open(path)):
            g=tuple(g);new=[]
            for v,r,x,X0 in V:
                seen=set();left=set();Q=set(map(tuple,X0))
                for X in sorted(Q):
                    if X in seen:continue
                    Y=orbit(g,X);seen.update(Y);D['input']+=len(Y)
                    assert Y.issubset(Q)
                    if tight(g,C,X,v,r,x,d,cc,False,small):
                        left.update(Y);D['out']+=len(Y)
                if left:
                    new.append([v,r,x,sorted(left)])
                    Z[tuple(v)]+=len(left)
            if new:
                print(json.dumps([i,j,g,C,new]),file=f,flush=True)
                print(j,[(r,x,len(LX))for v,r,x,LX in new],D,round(monotonic()-start,2),flush=True)
            raw.cache_clear();sym.cache_clear();coversB.cache_clear()
    print('done',path,D,Z,round(monotonic()-start,2))
    return out
def joint(g,C,v,r,x,a,table,maxcount=1):
    g=tuple(g);m=len(g);b=v.count(5);F=(1<<m)-1
    X0=list(map(tuple,table))
    X0.sort(key=lambda t:sum(map(int.bit_count,t)))
    h=tuple(4-i.bit_count()for i in g)
    E=[covers(X,m)for X in X0]
    p=[sum(z)-C[4]for z in E]
    lim=[20-sum(map(int.bit_count,X))for X in X0]
    D=Counter()
    @cache
    def K(i):return mr(g,X0[i],X0,10)
    def rec(A,R,B,Q):
        if len(A)==b or B>=(b-len(A))*(a+1):
            D['survive']+=1
            if D['survive']<=maxcount:print('S',A,B,Q,[p[i]for i in A])
            return D['survive']>=maxcount
        for i in range(A[-1] if A else 0,len(E)):
            if p[i]>B:break
            if not fits(E[i],R):continue
            u=sum(K(i)[j]for j in A)
            if u>lim[i]:continue
            H=tuple(q-K(j)[i] for q,j in zip(Q,A))
            if any(z<0 for z in H):continue
            D[len(A)+1]+=1
            if rec(A+(i,),sub(R,E[i]),B-p[i],H+(lim[i]-u,)):return True
        return False
    rec((),h,x,())
    return D
def allj(path,extra=0):
    T=monotonic();n=0
    for i,j,g,C,V in map(json.loads,open(path)):
        for v,r,x,X in V:
            val=joint(g,C,v,r,x,x//v.count(5)+extra,X)
            if val['survive']:print(j,v,(r,x),len(X),val,flush=True);n+=1
    print('joint left',path,n,round(monotonic()-T,2))
if __name__=='__main__':
    for s in sys.argv[1:]:
        parts=s.split(',')
        p=parts[0]
        for q in parts[1:]:
            if q[0]=='j':allj(p,int(q[1:]))
            else:p=refine(p,*map(int,q.split(':')))

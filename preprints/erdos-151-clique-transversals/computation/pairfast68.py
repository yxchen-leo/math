from superdom68 import *
def paired(g,b):
    n=len(g);F=(1<<n)-1
    L={}
    for vec,cs in enumeratecolumns(g,4,5,b):
        assert sum(vec)>=n-5
        for k,M in enumerate(cs):
            q=M
            for j,x in enumerate(cs):
                if j!=k:q&=~x
            e=tuple(x-((M^q)>>i&1) for i,x in enumerate(vec))
            L.setdefault(M,set()).add((e,q))
    out=set()
    room=[4-v.bit_count() for v in g]
    for M,S in L.items():
        for (a,Q),(c,T) in combinations_with_replacement(S,2):
            vec=tuple(x+y+((M^(Q&T))>>i&1) for i,(x,y) in enumerate(zip(a,c)))
            if sum(vec)<=b and all(x<=y for x,y in zip(vec,room)):
                out.add((vec,Q|T))
    reduced=[]
    for vec,Q in sorted(out,key=lambda s:(sum(s[0]),-s[1].bit_count())):
        if any(not Q&~Y and all(a>=b for a,b in zip(vec,h)) for h,Y,_ in reduced):continue
        reduced.append((vec,Q,None))
    return reduced
def tests(g,d,seen3):
    n=len(g);F=(1<<n)-1
    v=4*n-d
    b=(5 if n==8 else 3)
    room=tuple(4-x.bit_count() for x in g)
    t=v-(n-5)*(b-1)
    t2=v-(n-5)*b
    opts=paired(g,t)
    zmin=min((sum(z) for z,m,c in opts),default=30)
    norm=lambda a: [(i,m,c,sum(i)) for i,m,c in a]
    table=powers(g,tops(g,5,t))
    four=tops(g,4,t2)
    missed={}
    for m in range(1<<n):
        if any(m&g[i] for i in bits(m)):continue
        y=F
        for i in bits(m):y&=~g[i]
        missed.setdefault(m.bit_count(),set()).add(y)
    def cover(a,k,M):
        for x in missed[k]:
            left=tuple(y-((x&~M)>>i&1) for i,y in enumerate(a))
            if table(f,left):return True
        return False
    opts=norm(opts); four=norm(four)
    from functools import lru_cache
    @lru_cache(80000)
    def feasible(p,q,start,a,z,y):
        extra=sum(a)-(n-5)*f-zmin*p
        if extra<0:return False
        if not table(f,a):return False
        if p==q==0:return cover(a,k,y)
        items=opts if p else four
        for j in range(start,len(items)):
            h,W,cs,total=items[j]
            if total>extra+(zmin if p else 0):break
            if any(x<u for x,u in zip(a,h)):continue
            w=tuple(x-u for x,u in zip(a,h))
            if feasible(p-int(p!=0),q-int(p==0),0 if p==1 else j,w,z|W,y|(z&W)):return True
        return False
    result={}
    for b3 in range(3 if n==8 else 1):
        b=5+b3
        if n==9:b=3
        # a single pair of 3s can replace three 4s and add one 5.
        if b3>1 or b*(n-5)>v:continue
        for f in range(b+1):
            q=9-b-(b-f)-2*b3
            if q<0:continue
            p=b-f
            for k in sorted(missed,reverse=True):
                if b3 and k not in seen3:continue
                feasible.cache_clear()
                if feasible(p,q,0,room,F if b3 else 0,F if b3 else 0):
                    result[b3,f]=k
                    break
    return len(opts),result
def main(n):
    start=monotonic()
    with open('jointfast68_%d.jsonl'%n,'w') as out:
        for i,(g,d,c,s,u) in enumerate(map(json.loads,open('superdom%d_0.jsonl'%n))):
            if not u:continue
            if i==0 and n==9:continue
            seen3={k for k,p,w in u}
            x,z=tests(tuple(g),d,seen3)
            print(i,n,d,x,z,round(monotonic()-start),flush=True)
            print(json.dumps((g,d,x,list((k,f,b) for (k,f),b in z.items()))),file=out,flush=True)
if __name__=='__main__':main(int(sys.argv[1]))

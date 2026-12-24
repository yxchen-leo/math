"""Additional cases for s=397. Depends only on the standard library and the earlier checks."""
from verify67tenrows import *

def load(M):return tuple(max(0,t.bit_count()-1)for t in M)
def transpose(M):
    return tuple(sum((row>>i&1)<<j for j,row in enumerate(M))for i in range(4))

def joint(g,it,A):
    """A contains the five full groups. Try all necessary pair conditions."""
    def viable(i,j,M):
        room=tuple(3-t.bit_count()for t in it[i])
        first=sub(room,load(M))
        if min(first)<0:return False
        rem={first}
        for k in range(len(it)):
            if k in (i,j):continue
            rem={v for p in rem for w in pairload(g,it[i],it[k])
                 for v in [sub(p,w)] if min(v)>=0}
        return bool(rem)
    legal={}
    for i,j in combinations(A,2):
        legal[i,j]=[m for m in pairmat(g,it[i],it[j])
                    if viable(i,j,m) and viable(j,i,transpose(m))]
        if not legal[i,j]:return 1

    h={i:tuple(3-t.bit_count() for t in it[i])for i in A}
    edges={}
    pairs=sorted(legal,key=lambda ij:len(legal[ij]))
    def triangle(i,j,a):
        for k in A:
            if (i,k) not in edges or (j,k) not in edges:continue
            for x,row in enumerate(a):
                for y in bits(row):
                    if edges[i,k][x]&edges[j,k][y]:return True
        return False
    def fill(index):
        if index==len(pairs):return True
        i,j=pairs[index]
        for a in legal[i,j]:
            if triangle(i,j,a):continue
            b=transpose(a)
            E,D=h[i],h[j]
            h[i]=sub(E,load(a));h[j]=sub(D,load(b))
            if min(h[i]+h[j])>=0:
                edges[i,j]=a;edges[j,i]=b
                if fill(index+1):return True
                del edges[i,j];del edges[j,i]
            h[i]=E;h[j]=D
        return False
    return 0 if fill(0) else 2

@cache
def extra(g,h):
    # Two triples plus a small group, initially assumed missed everywhere.
    m=len(g);F=(1<<m)-1
    U=good_columns(g,3,sum(h))
    top=-1
    for e,Q in U:
        for f,S in U:
            left=sub(sub(h,e),f)
            if min(left)<0:continue
            for t,n in independent_rows(g):
                if n>3:continue
                q=F&~(dom(g,t)|Q|S)
                if all(left[i] for i in bits(q)):
                    top=max(top,sum(left)-q.bit_count())
    return top

def additional(g):
    T=monotonic()
    caps=tuple(3-v.bit_count() for v in g)
    # Seven fours, two threes, one group of size at most two.
    limit=max(sum(caps)-sum(h)+extra(g,h)
              for h in product(*(range(x+1)for x in caps))
              if sum(h)<=sum(caps)-7 and extra(g,h)>=0)
    all4=sorted((sum(z),z,c)for z,c in enumeratecolumns(g,3,4,limit-6))
    stats=Counter()
    def rec(it,cap,start,k):
        n=7-len(it)
        if n==0:
            delta=extra(g,cap)
            if delta<0:
                stats['missed']+=1
                return
            A=[j for j,X in enumerate(it) if fit(g,X,it[:j]+it[j+1:])]
            if len(A)+delta<5:
                stats['bound']+=1
                return
            assert len(A)==5 and delta==0
            reason=joint(g,it,A)
            assert reason,(g,it,A)
            stats[reason]+=1
            return
        for i in range(start,len(all4)):
            c,z,W=all4[i]
            if c*n>k:break
            h=sub(cap,z)
            if min(h)<0:continue
            rec(it+(W,),h,i,k-c)
    rec((),caps,0,limit)
    print('extra',g,limit,len(all4),sum(stats.values()),stats,round(monotonic()-T,2),flush=True)
def score():
    I=[0,1,1,2,2,2,3]
    score=[0,4,5,6,8]
    for a in range(5):
        for g in range(a+1):
            for q in range(1+min(12-a,[12,8,5,2,0][a])):
                t=a+q-g
                j,k=g+I[t//2],g+I[(t+1)//2]
                u=2*a+2*g+q
                assert score[j]+score[k]>=u
                if j<=2:assert u<=11
                if g<4:
                    assert u<=14
                    if k==4 and score[j]+score[k]==u:assert j==3
def main():
    if not __debug__:raise RuntimeError('Keep assertions on')
    score()
    G5=((0,16,8,4,2),(16,16,8,4,3),(2,1,24,20,12))
    for m in range(5,9):
        for g in small_graphs(m,3):
            p=room3(g,397)
            if not p:continue
            print(m,g,p,flush=True)
            if m==5:
                assert g in G5
                assert set(p)-set(room3(g,398))=={(397,7,2)}
            else:
                assert m==6 and g==(32,16,8,4,2,1) and p==[(398,6,2),(397,6,1)]
    for g in G5:additional(g)
if __name__=='__main__':main()

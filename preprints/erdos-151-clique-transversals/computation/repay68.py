from fans68 import *
def phi(g):
    a=[0]*(1<<len(g))
    for i in range(1,len(a)):
        j=i.bit_length()-1
        t=i^(1<<j)
        a[i]=a[t]+3-2*(t&g[j]).bit_count()
    return a
@cache
def payable(g):
    # Degree-two locations, excluding common neighbors of two degree-four vertices
    return sum(1<<i for i,e in enumerate(g) if e.bit_count()==2 and not all(g[j].bit_count()==4 for j in bits(e)))
@cache
def lower(g,paid=0,credit=0):
    a=phi(g)
    a=[b-(m&paid).bit_count()+(m&credit).bit_count() for m,b in enumerate(a)]
    assert min(a)>=0,(g,paid,credit,min(a))
    return tuple(min(a[m] for m in range(1,len(a)) if not m>>j&1) for j in range(len(g)))
def two(g):
    for m in range(1<<(len(g)-1)):
        R=[(x,y)for x,y in pairs(g) if not (m>>x^m>>y)&1]
        if len(R)==2:yield R
@cache
def baseline10():
    out={}
    for g in cm(10):
        if sum(map(int.bit_count,g))!=30:continue
        q=lower(g)
        for x,y in enumerate(g):
            c=y.bit_count()
            out[c]=min(out.get(c,10),q[x])
    return out
def profiles():
    H=json.load(open('data9k7.json'))
    for j,w,ll in H+[(49,[0,2,1,1,0,0,0,1,1],{})]:
        if w.count(0)<3 or max(w)>2 or w==[1,2,1,1,0,0,0,1,1]:continue
        # Degree-two recipient at position 0, or choose position 1 if necessary.
        g=cm(9)[j]
        if not ll:
            x=0
        else:
            x=next(i for i,t in enumerate(g) if not w[i] and t.bit_count()==2 and
                all(payable(cm(8)[a])>>b&1 for a,b,ds in ll[str(i)]))
        yield j,tuple(w),x

def relax(P,trace=False):
    out=[]
    for j,w,x in P:
        g=cm(9)[j]
        Q=[]
        for i,v in enumerate(w):
            d=g[i].bit_count()
            u=sorted(w[t]for t in bits(g[i]))
            if v==2:
                q=baseline10()[d]
            elif not v:
                q=min([lower(h,payable(h))[l] for h in cm(8) for l,r in enumerate(h)
                   if r.bit_count()==d and ((payable(h)>>l&1)==(x==i))]+[100])
            else:
                q=100
                for k,z,y in P:
                    h=cm(9)[k]
                    for l,r in enumerate(h):
                        if z[l]!=1 or r.bit_count()!=d or sorted(z[t]for t in bits(r))!=u:continue
                        q=min(q,lower(h,0,1<<y)[l])
            Q.append(q)
        if 100 in Q:continue
        if any(sum(Q[i]for i in set(sum(R,())))>=7 and min(sum(Q[i]for i in e) for e in R)>0 for R in two(g)):continue
        out.append((j,w,x))
        if trace:print(j,''.join(map(str,w)),x,Q)
    return out

if __name__=='__main__':
    print('ten',baseline10())
    P=list(profiles())
    print('all',len(P))
    while 1:
        N=relax(P,True)
        print('left',len(N))
        if len(P)==len(N):break
        P=N

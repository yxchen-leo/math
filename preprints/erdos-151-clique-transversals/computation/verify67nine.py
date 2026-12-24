"""Order 67, h=9. Minor finite calculations for the 388 threshold."""
import verify67eleven as e
import verify67tenrows as rows
from verify68pay import styles
from collections import Counter

def labels():
    lib,eight=e.startup()
    for t,k in ((32,7),(30,7),(28,5)):
        G0=list(e.order(9,t,k))
        G=[g for g in G0 if e.cuts(g) and e.bad(g)]
        print('labels',t,k,len(G0),len(G),flush=True)
        e.stage(9,t,G,k,0,lib,eight)

def caps():
    # Entries loss=20-u, w=h-8, q, a, g. At k>=8 the
    # total of 3*loss-4*w is bounded by 4 if sum(u)>=168.
    raw={(20-u,w,q,a,b) for w in range(6) for u,b,a,q in styles(2,w)}
    assert all(3*l>=4*w for l,w,q,a,b in raw)
    A=sorted(x for x in raw if 3*x[0]-4*x[1]<=4)
    print('possible individual entries',A,flush=True)
    hit=Counter()
    def rec(Q,start,d,r):
        if r<0:return
        if len(Q)==9:
            if sum(x[1] for x in Q)<8:return
            hit['generated']+=1
            # Columns shared with a specified other center are independent.
            # To carry q such columns takes at least ceil(q/(5-a)) neighbors.
            demands=[(q+4-a)//(5-a) for l,w,q,a,g in Q if q]
            if any(t>=len(demands) for t in demands):return
            hit['capacity']+=1
            print('required degrees',demands,flush=True)
            assert len(demands)>=3 and demands.count(len(demands)-1)>=2
            return
        for j in range(start,len(A)):
            l,w,q,a,g=A[j]
            if l>d:break
            rec(Q+[A[j]],j,d-l,r-3*l+4*w)
    rec([],0,12,4)
    print('eight rows',hit,flush=True)
    assert hit==Counter(generated=19,capacity=3)

def extensions():
    # At s>=400, no v insertion used. Four-point groups are compulsory
    # in the amounts below. Other groups, and v, are ignored.
    counts=Counter()
    for m in range(5,9):
        b=(400-364-4*m+1)//2
        for g in rows.small_graphs(m,3):
            D=sum(map(int.bit_count,g))
            if D+b*(m-4)>3*m:continue
            counts[m]+=1
            assert (m,b) in ((5,8),(6,6))
            print('row case',m,g,D,b,flush=True)
            rows.verify(g,b)
    assert counts==Counter({5:3,6:1})

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions required")
    labels()
    caps()
    extensions()
    print('complete',flush=True)


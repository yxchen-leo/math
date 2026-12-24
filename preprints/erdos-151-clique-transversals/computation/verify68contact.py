"""The order-68 calculation, a contact in F with two targets."""
from verify68rows import *
from verify68pay import EIGHT

def check_small():
    assert len(EIGHT)==7
    for G in EIGHT:
        for x,y in combinations(range(8),2):
            if G[x]>>y&1:continue
            assert min((G[x]&~G[y]).bit_count(),(G[y]&~G[x]).bit_count())<=2
    # Allow 12 columns at any one center. The r=4 scores here are
    # also needed in the rollback after extending a 9-element link.
    for r,s,M in [(4,[0,4,6,7,8,10],[12,11,8,5,2,0]),
                  (3,[0,4,5,6,8],[12,8,5,2,0])]:
        for a,m in enumerate(M):
            for g in range(a+1):
                for q in range(1+min(m,12-a)):
                    h=a+q-g
                    i,j=[g+[0,1,1,2,2,2,3][k] for k in (h//2,(h+1)//2)]
                    assert s[i]+s[j]>=2*a+2*g+q
    print('eight links and scores OK',flush=True)

def check_nine():
    begin=monotonic()
    tally=Counter()
    for G in small_graphs(9,4):
        tally['graphs']+=1
        deg=[x.bit_count() for x in G]
        budget=36-sum(deg)
        c=costs(G,4)
        assert c[1]==0
        # The per-group bound at a double contact holds without the
        # extra allowance. It is only the total that may exceed it.
        s2=310+cap(4,c,budget+2)[0]
        s4=310+cap(4,c,budget+4)[0]
        tally['max_one']=max(tally['max_one'],s2)
        assert s2<391,(G,s2)
        if s4>=392:
            tally['two_screen']+=1
            assert not any(d==3 and any(deg[j]==3 for j in bits(G[i]))
                           for i,d in enumerate(deg)),(G,s4)
        if s2<390:continue
        for x,a in enumerate(deg):
            if a!=3:continue
            Q=511^G[x]^(1<<x)
            if sum((G[z]&Q).bit_count() for z in bits(Q))>8:continue
            tally['solitary']+=1
            relaxed=deg[:]
            relaxed[x]-=2
            if not maximal(G,4,390-337-36,c,relaxed):continue
            tally['domination']+=1
            room=tuple(4-d for d in relaxed)
            assert not supercheck(G,sum(deg),c,390,room=room,forbid=1<<x),(G,x)
    print('nine',tally,round(monotonic()-begin,1),flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions are required')
    check_small()
    check_nine()

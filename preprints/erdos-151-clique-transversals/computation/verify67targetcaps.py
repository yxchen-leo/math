"""Small tables for contact savings and the radius-one and -two bounds."""
from verify68pay import styles
from verify68high import graphs,bits
from verify9 import odd

def caprows():
    caps=[]
    for extra in (0,1,2,3):
        c=[max(u for u,g,a,q in styles(2,w)
               if a+extra<=5 and q<=[0,2,5,8,13,17][5-a-extra])for w in range(6)]
        caps.append(c)
    print('value caps',caps)
    opt=[0]+[-1000]*8
    for i in range(9):
        opt=[max(opt[t-w]+caps[2 if i==0 else 0][w]for w in range(min(t,5)+1))
             for t in range(9)]
    print('two contacts with one common target',opt)
    assert opt[8]==164
    scores=(6,6,6,7,8,10)
    alpha=(0,1,1,2,2,2)
    for rem,goal in ((1,0),(2,0)):
        best=-99
        for u,g,a,q in styles(2,0):
            if not g+rem<=a<=4 or q>[0,2,5,8,13][4-a]:continue
            e=a-g+q-rem
            best=max(best,u-sum(scores[g+alpha[z]]for z in (e//2,(e+1)//2)))
        print('shared columns removed',rem,best)
        assert best<=goal

def small():
    for n in (5,6):
        L=[g for g in graphs(n) if all(g) and any(odd(g,i,0)for i in range(n))]
        bound=max((x&y).bit_count()for g in L for i,x in enumerate(g)for j,y in enumerate(g) if i!=j)
        print('support links',n,len(L),bound)
        assert bound<=n-4
    for r,lb in ((1,4),(2,6)):
        for a in range(r+2):
            for g in range(min(a,r)+1):
                for q in range([0,2,5,8][r+1-a]+1):
                    u=2*(a+g)+q
                    if u>=lb:print('nonfull',r,u,a,g,q,'extra at most',2*(a-g)+q/2)
                    assert u<=4*(r+1)-2
                    if r==1 and u==6:assert (a,g,q)in ((2,1,0),(1,1,2))
                    if r==1 and u>=4:
                        alone=[0,2,5][2-a]-q
                        if u==6 or (u==5 and a==0):assert alone<=0
                        if u==5:assert alone<=1
                        if u==4:assert alone<=2
                    if r==2 and u==10:assert (a,g,q)in ((3,2,0),(2,2,2))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('keep assertions on')
    caprows()
    small()
    print('complete')


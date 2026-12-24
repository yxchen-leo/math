from multi67 import *
@cache
def can3(g,caps,d=3):
    m=len(g);F=(1<<m)-1
    S={(caps,0,0)}
    U=good_columns(g,3,sum(caps))
    for _ in range(d):
        P=set()
        for h,a,b in S:
            for row,t in U:
                r=sub(h,row)
                if min(r)<0:continue
                P.add((r,a|t,b|(a&t)))
        S=P
    out=set()
    Bs=[(i,dom(g,i)) for i,n in independent_rows(g) if n<=3]
    for h,a,b in S:
        need=sum((not x)<<i for i,x in enumerate(h)) & ~b
        for i,D in Bs:
            if not need&~D:out.add(i)
    return out
def filter7(g):
    for ls,it,caps in test(g,7,8+(g[0]==0),4):
        B=can3(g,caps)
        flags=[j for j,X in enumerate(it) if fit(g,X,it[:j]+it[j+1:])]
        print('opts',ls,caps,list(B),flags,flush=True)
if __name__=='__main__':
 for g in [(0,16,8,4,2),(16,16,8,4,3)]:filter7(g)

from edge9 import *
import sys
def storeD(D,name):
    U=[]
    for a,H in D:
        g=ALL[a]
        m,k=supply(g)[3:]
        for M in goodM(g,H):
            u,v=feature(g,H,M)[3:]
            U.append([a,H,M,len(g),star(g,H),u-m,v-k])
    json.dump(U,open(name+'.json','w'))
    print(name,len(D),len(U),'48,51',sum(a==48 for a,H in D),sum(a==51 for a,H in D),flush=True)
def stages(check):
    D={}
    if not check:
        import edge9
        edge9.agree=lambda *args: True
    tag='s9'+str(int(check))
    for a,g in enumerate(ALL):
        for H in masks(g):
            T=domain(g,H)
            if all(T):D[a,H]=T
    storeD(D,tag+'a')
    for (a,H),T in list(D.items()):
        result=clean(ALL[a],T)
        if result:D[a,H]=result
        else:del D[a,H]
    storeD(D,tag+'b')
    n=0
    while True:
        n+=1
        R=defaultdict(set)
        for (a,H),T in D.items():
            g=ALL[a]
            for x,C in enumerate(T):
                for b,i,p in C:
                    R[b,i,touch(g,x)[0]].add((a,x))
        old=sum(len(C) for T in D.values()for C in T)
        for a,H in list(D):
            g=ALL[a]
            T=clean(g,[frozenset((b,i,p) for b,i,p in C if (b,i) in R[a,x,H>>x&1])
                       for x,C in enumerate(D[a,H])])
            if not T:del D[a,H]
            else:D[a,H]=T
        storeD(D,tag+'c'+str(n))
        if sum(len(C)for T in D.values()for C in T)==old:break
if __name__=='__main__':stages(int(sys.argv[1]))

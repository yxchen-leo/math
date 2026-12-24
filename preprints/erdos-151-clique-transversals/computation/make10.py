import json,sys
from verify9 import *
from time import monotonic
from links import bad
def makelinks(n):
    x=monotonic()
    gg=[]
    stats=Counter()
    for g in graphs(n):
        if min(map(int.bit_count,g))<2 or max(map(int.bit_count,g))>5:continue
        if not bad(g):continue
        t=len(edges(g))*2
        stats[t]+=1
        gg.append(g)
    print(n,stats,len(gg),monotonic()-x,flush=True)
    json.dump(gg,open('all'+str(n)+'.json','w'))

def readlinks(n):
    return tuple(tuple(g) for g in json.load(open('all'+str(n)+'.json')))
def all_links(n=10):
    return sum((readlinks(j) for j in range(8,n+1)),())
if __name__=='__main__':
    for n in (8,9,10):makelinks(n)

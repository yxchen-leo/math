"""Search for consistent neighborhoods above the 9-vertex cases."""
from verify68high import *
from pathlib import Path
import json
from collections import defaultdict
@cache
def cm(n):
    return [tuple(h) for h in json.load(open('links%d.json'%n))]

def all_low(a,w):
    g=cm(9)[a]
    low=stronger(g,tuple(w),blocked(g),cm(8))
    return low

def images(g,w,x,low=None,limitpositive=False):
    h=8+w[x]
    if low is not None and x in low:
        possible=low[x]
    else:
        possible=((f,i,P) for f in cm(h)
                  if (h<9 or sum(map(int.bit_count,f))<=28+(h-9)*2)
                  for i,u in enumerate(f) if u.bit_count()==g[x].bit_count()
                  for P in permutations(bits(u)))
    outs=defaultdict(set)
    for G,i,P in possible:
        common=list(bits(g[x]))
        if any(G[j].bit_count()>min(h,8+w[y])-4 or
               (h==8 and w[y]==0 and G[j].bit_count()==4) or
               (h==9 and w[y]==1 and G[j].bit_count()==5)
               for y,j in zip(common,P)):continue
        t=sum(map(int.bit_count,G))
        if h==9 and t==28 and limitpositive:
            if not any(e==G and b[i]==1 and all(b[j]==w[y] for y,j in zip(common,P)) for e,b in limitpositive):
                continue
        Y=list(bits((1<<h)-1-(1<<i)-G[i]))
        projected=tuple(sum(((G[z]>>j)&1)<<y for y,j in zip(common,P)) for z in Y)
        order=sorted(range(len(Y)),key=lambda a:projected[a])
        lab=tuple(projected[a] for a in order)
        tail=tuple(sum((G[Y[a]]>>Y[b]&1)<<k for k,b in enumerate(order)) for a in order)
        outs[lab].add((tail,t))
    return outs
def base(a=49):
    if a==49:w=(1,2,1,1,0,0,0,1,1)
    elif a==59:w=(0,0,0,0,1,1,1,1,3)
    return cm(9)[a],w,all_low(a,w)
def around():
    g,w,low=base()
    for x in range(9):
        im=images(g,w,x,low)
        print(x,list(bits(g[x])),len(im),sum(map(len,im.values())))
        if x in low:
            for q,r in list(im.items())[:8]:print([tuple(bits(m)) for m in q],r)
if __name__=='__main__':around()

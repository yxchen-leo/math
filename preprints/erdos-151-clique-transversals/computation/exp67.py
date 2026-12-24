from runram import *
from random import Random
import sys
r.begin_search.argtypes=[c.POINTER(c.c_ulonglong),c.c_ulonglong,c.c_int]
def gg(cb=1):
    info=(c.c_int*8)()
    arr=pack([0]*67)
    r.getgraph(arr,info,cb)
    return [arr[2*i]+(arr[2*i+1]<<64) for i in range(67)],list(info)
def save(path,G):
    path.write_text(''.join(f'{m:067b}'[::-1]+'\n' for m in G))
def run(case=0,seed=104,rounds=20,steps=500,pr=0):
    rng=Random(seed)
    G,val=load(case)
    best=val
    start=monotonic()
    for j in range(rounds):
        if not best:break
        w=rng.choice((80,120,180,220,300,450,550,750))
        noise=rng.choice((10,20,30,40,80,100,150))
        t=rng.choice((4,7,10,15,25,35))
        f=rng.choice((0,0,50,120,180))
        assert r.begin_search(pack(G),rng.getrandbits(60),w)==best
        res=r.iterate(steps,w,noise,t,f)
        if res<0:raise ValueError('error')
        H,v=gg()
        if res<best:
            best=res
            G=H
            save(Path('r67-%s-%s.txt'%(seed,best)),G)
            print('new',seed,round(monotonic()-start,1),j,steps,w,noise,t,f,v,flush=True)
        elif j%20==0 or pr:print('current',seed,round(monotonic()-start,1),j,steps,w,noise,t,f,v,flush=True)
        assert r.loadgraph(pack(H))==best
    print('done',best,monotonic()-start,flush=True)
if __name__=='__main__':
    run(*map(int,sys.argv[1:]))

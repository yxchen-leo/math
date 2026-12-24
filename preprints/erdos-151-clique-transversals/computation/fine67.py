from exp67 import *
def obtain(file):
    return [int(l[::-1],2)for l in Path(file).read_text().split()]
def run2(path,seed=127,rounds=500,steps=120,mode=0):
    rng=Random(seed)
    G=obtain(path)
    best=r.loadgraph(pack(G))
    pool=[(best,tuple(G))]
    start=monotonic()
    for j in range(rounds):
        if not best:break
        w=rng.choice((5,10,15,20,25,30,40,60,80))*(2 if mode==1 else 1)
        noise=rng.choice((0,1,2,3,4,6,7,9,12,15,18))
        t=rng.choice((3,5,7,10,15,22,30))
        f=rng.choice((0,0,10,50,90,150))
        if mode==2:noise+=rng.randrange(12)
        if mode>0 and rng.random()<.5 and j%5:
            val,T=rng.choice(pool[:1+rng.randrange(len(pool))])
        else:val,T=best,G
        assert r.begin_search(pack(T),rng.getrandbits(60),w)==val
        res=r.iterate(steps,w,noise,t,f)
        if res<0:raise ValueError('error')
        H,v=gg()
        if res<best:
            best=res
            G=H
            save(Path('r67-%s-%s.txt'%(seed,best)),G)
            print('new',seed,round(monotonic()-start,1),j,steps,w,noise,t,f,v,flush=True)
        elif j%150==0:print('cycle',seed,round(monotonic()-start,1),j,steps,w,noise,t,f,v,flush=True)
        if mode>0:
            Z,u=gg(0)
            for row,vs in ((H,res),(Z,v[0]+100000*v[1])):
                if vs>best+100:continue
                if (vs,tuple(row)) not in pool:pool.append((vs,tuple(row)))
            if len(pool)>50:
                pool=sorted(pool)[:40]
        assert r.loadgraph(pack(H))==res
    print('done',best,monotonic()-start,flush=True)
if __name__=='__main__':
    run2(sys.argv[1],*map(int,sys.argv[2:]))

from packlite import *
def easy(g,w,x,T):
    c=g[x].bit_count()
    k=T.bit_count()
    n=7+w[x]+k-c
    if not k or n==7:return trivial(k)
    if n<=4:return (3,) if k==1 else generic(4,k)
    if n==5 and k==2 and strong5:return generic(5,2)
    if n==6 and k==2 and strong6:return generic(6,2)
    if n==6 and k==3 and strong3:return generic(6,3)
    if n-k<=3:
        return tuple((1<<i)|(1<<j) for i,j in combinations(range(1<<k),2))
    return trivial(k)
if __name__=='__main__':
    restore.pack=easy
    strong6=True; strong5=False; strong3=False
    scan9()


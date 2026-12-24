from realize68 import *
def test():
    g,w,low=base()
    prof=[images(g,w,x,low) for x in range(9)]
    m=9
    u=writes(g,w,m,[])
    F,rows,keys=setup(g,w,prof,u,[])
    active=consistent(F,rows,keys,prof,g,w)
    for x in (0,1,2,7,4,6):
        for t in range(30 if x==1 else 28 if w[x] else 24,19,-2):
            a=[k for r,k in keys[x].items() if any(l>=t for h,l in prof[x][r])]
            if not a:continue
            F.clause(*a)
            val=F.solve('testt68',15)
            F.C.pop()
            if val is not None:
                print(x,t,[(tuple(bits(M)),B) for i,(M,B) in rows.items() if i in val],flush=True)
                break
if __name__=='__main__':test()

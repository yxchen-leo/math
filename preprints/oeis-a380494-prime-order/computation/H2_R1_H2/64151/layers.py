from prototype import *

def tier(prev,H,lo,hi,mu,muoth,r0,r3,steps=7,m2=10000):
    top,bot=newrates(r0,r3,lo,mu,muoth,m2)
    U=H.copy()
    for i in range(steps):
        win=np.where(U[None,:]>=bot[:,None],U[None,:],prev/lo)
        new=top+(ps*np.minimum(U[:,None],win)).sum(axis=1)
        U=np.minimum(U,new)
    nextprev=np.maximum(prev,np.where(U[None,:]>=bot[:,None],U[None,:]*hi,0))
    return U,bot,top,nextprev

def run(verbose=True):
    H,a,b=crude(.0001)
    prev=np.broadcast_to(H[None,:]*.0001,(len(H),len(H)))
    for lo,hi,mu,muoth in [(.0001,.002,74,79),(.002,.05,65,70),(.05,.30,50,56),
                         (.30,.7,35,41),(.7,.94,14,18),(.94,.99,8,12),(.99,1.02,6.8,9)]:
        U,bot,top,prev=tier(prev,H,lo,hi,mu,muoth,a,b,8)
        r,s=overlap(U)
        print(lo,'peak',round(U.max(),5),round(U[cl>0].max(),5),
              'overlaps',round(r,5),round(s,5),'norm',round(weights@U,5))
        print("  m2",round(secmom(U,lo,hi),1),"steals",[(x,round(1000000*(U-top)[radius+x])) for x in [-36,-18,-9,0,9,18,36,54]])
        if verbose and lo>=.7:
            for clss in range(3):
                arr=optimize_bias(U,bot,lo,hi,step=3,clss=clss)
                print(" bias",clss,np.round(arr,5))
    return U,bot,top,prev

if __name__=='__main__':run()

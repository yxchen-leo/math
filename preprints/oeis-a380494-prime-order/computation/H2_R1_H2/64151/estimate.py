"""Floating-point trial of the comparison including all earlier bands."""
from layers import *

def words():
    ans=[]
    for t in d:
        if t%9!=1:
            ans.append(1.1)
            continue
        t=int(t)
        y=(pow(10,7128,t)-1)%t
        top={};w=1
        for i in range(7128):
            top[w]=i;w=10*w%t
        pair=max(((max(j,top[(y-x)%t]),min(j,top[(y-x)%t])) for x,j in top.items() if (y-x)%t in top),default=None)
        ans.append(1.1 if not pair else 1-10**(pair[0]-7128)-10**(pair[1]-7128))
    return np.array(ans)

def run2(verbose=True):
    y=words()
    H,a,b=crude(.0001)
    prev=np.broadcast_to(H[None,:]*.0001,(len(H),len(H)))
    prevD=H*.0001
    idx=radius-18
    a=.433;b=.712
    for lo,hi,mu,muoth,M2 in [(.0001,.003,74,79,5800),(.003,.12,65,70,5000),(.12,.55,50,56,2800),
                         (.55,.78,12,16,930),(.78,.96,8,12,540),(.96,.99,6.7,9,440),(.99,1.02,6.05,9,400)]:
        s0=time()
        u0,l0=newrates(a,b,lo,90,90)
        if lo>=.55:
            print(" from H",secmom(H,lo,hi),[min(optimize_bias(H,l0,lo,hi,parts=4,step=2,clss=cc)) for cc in range(3)])
        U0,L0,_,_=tier(prev,H,lo,hi,mu+3,muoth+5,a,b,6,m2=M2+400)
        if lo>=.55:
            print(" from U0",secmom(U0,lo,hi),[min(optimize_bias(U0,L0,lo,hi,parts=6,step=3,clss=cc)) for cc in range(3)])
        U,bot,top,prev=tier(prev,U0,lo,hi,mu,muoth,a,b,5,m2=M2)
        raw=(ps*np.minimum(U[:,None],prev/lo)).sum(axis=1)
        relop=(dp*d[:,None]-dp[idx]*d[idx])/e
        sl=(relop[:,136]-relop[:,134])/2
        err=np.max((relop-relop[:,135,None]-sl[:,None]*Z)/np.maximum(1,Z**2),axis=1)
        relu=relop[:,135]+np.maximum(0,sl)*mu+err*M2+2*34000*2.2e-12/lo
        mask=(U>=bot[idx]) & ((cl>0) | (relu+raw>=0))
        prevD=np.maximum(prevD,np.where(mask,U*hi,0))
        print("steal nominal & refined",np.round([ps[idx]@prev[idx],ps[idx]@prevD],8),"rivals",v[mask & (cl==0)][:45])
        print("lo",lo,'peak',round(U.max(),6),round(U[cl>0].max(),6),'norm',round(weights@U,5),'time',round(time()-s0,3))
        print("  m2",round(secmom(U,lo,hi),1),"steals",[(x,round(1000000*(U-top)[radius+x])) for x in [-36,-18,-9,0,9,18,36,54]])
        if lo>=.55:
            print("   bias", [np.round(optimize_bias(U,bot,lo,hi,parts=10,step=4,clss=i),4) for i in range(3)])
            cap=min(hi,1/bot[radius])
            bound=cap*U
            print("  cap",cap, "danger",[(int(d[i]),round(y[i]-bound[i],6)) for i in np.where(bound>y-.001)[0]])
            for target in [32059,32041,32113,32131]:
                i=target-d[0]
                diff=improve(target-e,mu,frac=1)[0] if target<e else -1
                up,l=linear_bounds(mu,M2,rel=True)
                diff=min(up[i],diff if target<e else 1)
                best=min(U[i]*cap,target/e+diff*target/e*(1 if diff<0 else cap)+(U[i]-top[i])*cap+2e-7)
                print("   D",target,"bound",round(best,8),"margin",round(y[i]-best,8))
    return U,bot,top,prev

if __name__=='__main__':run2()

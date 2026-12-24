from tails import *
from itertools import product
def test():
    assert __debug__
    cases=0; regular=0; high=0; big=[]
    for d in range(1,7):
        for ks in product(range(-2,3),repeat=d):
            for a in range(1,4):
                k=[*ks,a]
                for j in (-1,1,2):
                    p=normalize(k,j)
                    # More than 2d points of independent evaluation.
                    for e in range(12,12+2*d+1):
                        t=1<<e
                        u=evalpoly(t,k)
                        assert (u*u^(u+j)**2)==evalpoly(t,p)
                    cases+=1
                    r=square_root(p)
                    if not r:continue
                    if j==2:continue
                    l=len(r)-1; h=d-l
                    assert l>=h>0
                    top=0
                    if l!=h:
                        top=r[-1]
                        assert abs(top).bit_count()==1 and abs(top)>=2 and not any(r[h+1:l])
                        high+=1
                        if len(big)<3:big.append((k,j,r))
                    else:regular+=1
                    assert recover(k[:h+1],d,j,top)==(k,r)
    print('Normalizations',cases,'regular',regular,'higher degree',high,big)
    assert regular
    # Three genuine high-borrow identities for one shift.
    for k,r in [
        ([-5,-12,-2,-4,-14,40],[3,4,-2,4]),
        ([-5,-24,-8,-32,-224,1280],[3,8,-8,32]),
        ([0,-24,-24,4832,3296,384768],[1,-24,-248,32])]:
        assert recover(k[:3],5,1,r[-1])==(k,r)
        assert square_root(normalize(k,1))==r
        assert square_root(normalize(k,2)) is None
        for m in range(55,66):
            t=1<<m
            u=evalpoly(t,k)
            assert u*u^(u+1)**2==evalpoly(t,r)**2
    print("Positive high-borrow cases",3)
    # A constructed polynomial with high carry in the square. Test the root
    # filtering even when the high coefficient is a square but low terms fail.
    for k in [[0,1,-1,2],[0,-1,-1,2],[0,1,-2,1]]:
        p=normalize(k,1)
        assert evalpoly(1<<40,p)==evalpoly(1<<40,k)**2^(evalpoly(1<<40,k)+1)**2
    for j in (-1,1):
        for h in range(1,9):
            for a in (2,4,8,64):
                k=[0]*h+[-a]+[0]*(h-1)+[a*a//2]
                assert recover(k[:h+1],h*2,j)[0]==k
if __name__=='__main__':test()

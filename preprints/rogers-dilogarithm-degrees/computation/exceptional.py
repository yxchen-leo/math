"""Rational exclusion of the 14 residual factors. Standard library only."""
from math import comb
# Increasing coefficients, centre (a+ib)/10000, prime for irreducibility.
WITNESSES={
(-10,3,-7,10):([1,-1,-2,1,-5,29,-43,26,-8,1],-2050,4980,7),
(-8,3,-7,6):([-1,1,5,-10,5,0,1],6713,3435,2),
(-7,4,-6,7):([-1,2,4,-15,15,-5,1],6020,3241,11),
(-4,1,-7,6):([-1,5,-9,5,0,1],-7678,24434,2),
(-4,1,-6,7):([-1,6,-15,15,-5,1],18303,24812,2),
(-4,1,-5,8):([1,-6,20,-30,20,-7,1],14543,15197,2),
(-4,1,-2,5):([-1,0,0,5,-4,1],-3152,4337,2),
(-4,9,4,-3):([-1,6,-15,17,-7,1],3510,2725,2),
(-3,2,-6,7):([-1,6,-14,14,-5,1],18141,22507,3),
(-3,2,-2,5):([-1,0,5,-4,1],19061,9343,5),
(-2,3,4,-1):([1,-3,1,1,1],-10783,14203,2),
(-1,4,2,3):([-1,4,-1,-2,1],15349,5515,5),
(-1,4,6,1):([-1,4,-1,-1,-1,0,1],-5106,12301,11),
(1,6,2,3):([-1,0,-4,8,-5,1],-1421,3929,3)
}

def trim(F):
    while F and F[-1]==0:F.pop()
    return F

def rem(F,G,p):
    F=trim([x%p for x in F])
    a=pow(G[-1],-1,p)
    while len(F)>=len(G):
        k=F[-1]*a%p
        i=len(F)-len(G)
        for j,b in enumerate(G):F[i+j]=(F[i+j]-b*k)%p
        trim(F)
    return F

def gcd(F,G,p):
    while G:F,G=G,rem(F,G,p)
    return F

def irreducible(F,p):
    assert p in (2,3,5,7,11) and F[-1]==1
    d=len(F)-1
    G=[x%p for x in F]
    T=[0,1]
    # No irreducible factor of degree 1 through floor(d/2).
    for _ in range(d//2):
        H=[0]*(p*d+1)
        for j,a in enumerate(T):H[j*p]=a
        T=rem(H,G,p)
        H=T+[0,0]
        H[1]-=1
        assert len(gcd(G,trim([x%p for x in H]),p))==1

def exclude(row):
    F,a,b,p=WITNESSES[row]
    irreducible(F,p)
    d=len(F)-1
    D=10000
    R=5
    # On |Y|=1 expand D^d F((a+i*b+R*Y)/D).
    coeffs=[]
    for j in range(d+1):
        u=v=0
        for k in range(d,j-1,-1):
            u,v=a*u-b*v+F[k]*comb(k,j)*D**(d-k),b*u+a*v
        coeffs.append((u*R**j,v*R**j))
    u,v=coeffs[1]
    # Rouche: linear term dominates all others.
    assert max(abs(u),abs(v))>sum(abs(u)+abs(v) for i,(u,v) in enumerate(coeffs) if i!=1)
    # The disk is contained in Im(x)/max(1,|x|^2,|1-x|^2)>1/7.
    assert 7*(b-R)*D>max(D*D,(max(abs(a),abs(D-a))+R)**2+(abs(b)+R)**2)
    return F

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O.')
    for r in WITNESSES:exclude(r)
    print('verified',len(WITNESSES),'irreducibilities and disks')

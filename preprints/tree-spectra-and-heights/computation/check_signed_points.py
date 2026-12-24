from math import gcd

def quad_mul(x,y):
    a,b=x
    c,d=y
    return a*c+2*b*d, a*d+b*c

def quad_pow(x,n):
    z=(1,0)
    while n:
        if n%2:
            z=quad_mul(z,x)
        x=quad_mul(x,x)
        n//=2
    return z

def point(m,n,k,s=1,t=1):
    z=quad_mul(quad_pow((3,s),m),quad_pow((5,2*t),n))
    a,b=quad_mul(z,quad_pow((3,2 if k>=0 else -2),abs(k)))
    B=a*a-2*b*b
    assert gcd(a,b)==1 and B==7**m*17**n
    assert B%3
    # A=b^2, B=a^2-2 b^2, order 0000,...,1111
    A=b*b
    T=[0]*16
    for h in (4,8):
        T[h],T[h+1],T[h+2]=2*A,B,B
    T[1],T[2],T[3]=A,A,2*B
    J=sum((-1)**i.bit_count()*u*T[15-i] for i,u in enumerate(T))
    assert J==4*B*B and sum(u*u for u in T)==10*A*A+8*B*B
    assert gcd(*T)==1
    return a,b,J

assert point(2,1,-1)==(29,-2,2775556)
count=0
for m in range(9):
    for n in range(9):
        for k in range(-9,10):
            for s in (-1,1):
                for t in (-1,1):
                    point(m,n,k,s,t)
                    count+=1
print("PASS",count,"primitive inputs and signed choices")

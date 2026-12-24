"""Second implementation of the bulk check, using exact multivariate polynomial arithmetic."""
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ
from time import monotonic
R,X,Y,Z,T=ring('X,Y,Z,T',ZZ)

def rem(m,s,p,region):
    # Here p = l - j. Reflection interchanges the two factors.
    k=m+s
    a=2*T+3
    r=k+s+a-1
    d=(k+1)*(a+k-1)*(m+1+p)*(m+1-p)*(r-p)*(r+p)
    def off(v):
        return k*(a+k)*(k-s+v+1)*(k-s+v)*(a+k+s+v)*(a+k+s+v-1)
    def jump(v):
        i=s-v
        return (i*(i+2*T+2)*(i+T)*(i+T+1)*
                (r+v)*(r+v+1)*(m-v)*(m-v+1))
    N=2*s**2*(m-1)*(m+2*s-5)
    D=6*s**2+(m-1)*(m+2*s-5)
    def w(v):return N+((v+1)**2-1)*D
    ca=2*(k**2+2*k+m+1)
    cb=m*s*(m+2*s+3)
    if region=='long':
        cb*=(s+T)*(s+T+1)
    else:
        ca*=(2*s+1)**2
        cb*=s*(s+1)*(2*s+2*T+1)**2
    def piece(v):
        return ((d-off(v))*cb*w(v) - ca*(v+1)*jump(v)*N)*w(-v)
    h=piece(p)+piece(-p)
    if region=='last':
        h=(4*h).exquo((T+s+p+1)*(2*T+2*s+1)*(2*T+2+s+p))
    if region=='pre':
        h=h.exquo(T+s+p+1)
    if any(v<0 for v in h.values()):
        raise ArithmeticError((region,m,s,p,len(h),sum(v<0 for v in h.values())))
    return len(h)

def run():
    clock=monotonic()
    for region in ['long','short','last','pre']:
        nums=[]
        if region in ('long','short'):
            for j in range(17):
                p=16+Z if j==16 else R(j)
                if region=='long':
                    s=(16 if j<16 else p)+Y
                    m=s+1+X
                else:
                    m=(16 if j<16 else p+1)+Y
                    s=m+X
                nums.append(rem(m,s,p,region))
        else:
            m=16+Y
            p=m+int(region=='last')
            s=p+X
            nums.append(rem(m,s,p,region))
        print(region,len(nums),sum(nums),nums[-1],round(monotonic()-clock,2),flush=True)
if __name__=='__main__':run()
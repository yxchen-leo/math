"""Recover k from a single signed shift. Includes the high-borrow cases.
For arbitrary integer leading coefficients we solve the XOR equations over Z.
"""
from lift import conv,inverse,evalpoly,sq,isqrt

def normalize(k,j):
    """Exact polynomial for large dyadic X, independently computing both squares."""
    assert k[-1]>0
    a=list(k);b=list(k);b[0]+=j
    r=[];ca=cb=0
    for i in range(2*len(k)-1):
        x=conv(a,i)-ca
        y=conv(b,i)-cb
        r.append((x^y)+(ca^cb))
        ca=int(x<0);cb=int(y<0)
    assert ca==cb==0
    while r and r[-1]==0:r.pop()
    return r
def square_root(p):
    if not p:return [0]
    v=next(i for i,x in enumerate(p)if x)
    if len(p)%2==0 or v%2 or not sq(p[v]) or not sq(p[-1]):return
    r=[isqrt(p[v])]
    for i in range(1,(len(p)-v+1)//2):
        delta=p[v+i]-conv(r,i)
        a,s=divmod(delta,2*r[0])
        if s:return
        r.append(a)
    if all(conv(r,i)==p[v+i]for i in range(len(r),len(p)-v)):
        return [0]*(v//2)+r

def recover(k0,d,j=1,top=0):
    """When top=0, j has no extra degree. Else |top| is a power of 2.
    For d/2 < l < d, R_j = low part of degree h=d-l + top*X^l.
    """
    c=k0[0]; h=len(k0)-1; l=d-h
    assert j in (1,-1)
    assert (top==0 and h==l)or(top and 0<h<l and abs(top).bit_count()==1 and abs(top)>=2)
    k=list(k0)
    r=[]
    ca=cb=0
    for i in range(d+1):
        w=conv(k,i)
        x=w-ca
        y=w-cb+j*j*(i==0)
        adjust=ca^cb
        if i<=h:
            y+=2*j*k[i]
            z=(x^y)+adjust
            if i==0:
                if not z or not sq(z):return
                r.append(isqrt(z))
            else:
                u,v=divmod(z-conv(r,i),2*r[0])
                if v:return
                r.append(u)
            if i==h and top:
                r.extend([0]*(l-h-1));r.append(top)
        else:
            v=inverse(x,y,conv(r,i)-adjust,c*j)
            if v is None:return
            a=v*j
            k.append(a)
            x+=2*c*a
            y+=2*(c+j)*a
        ca=int(x<0);cb=int(y<0)
    if k[-1]<=0 or (ca!=cb)!=bool(top):return
    if top:
        for i in range(d+1,2*l):
            if conv(k,i):return
        w=conv(k,2*l)
        if not w or (w & -w)*2 != top*top:return
    return k,r

def pair(k0,d,js,j,top=0):
    assert j in js and js[0]==1
    return assemble(recover(k0,d,j,top),js,j)
def assemble(first,js,j):
    if not first:return
    k,r=first
    other=js[1] if j==1 else js[0]
    s=square_root(normalize(k,other))
    if not s:return
    roots={j:r,other:s}
    for v,q in roots.items():
        p=normalize(k,v)
        assert p==[conv(q,i)for i in range(2*len(q)-1)]
        for e in (5+2*max(map(int.bit_length,k))+len(k),199):
            if e==199 and max(map(int.bit_length,k))>85:continue
            x=1<<e
            u=evalpoly(x,k)
            assert u*u^(u+v)**2==evalpoly(x,q)**2
    return k,roots

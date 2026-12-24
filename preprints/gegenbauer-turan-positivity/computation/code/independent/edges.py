"""Verify the low and high bands separately in SymPy over ZZ."""
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ
from time import monotonic
from math import factorial as fac
R,X,T=ring('X,T',ZZ)

def check(p,loc):
    if not p or min(p.values())<0:raise ArithmeticError((loc,len(p),sum(v<0 for v in p.values())))
    return len(p)

def expand(h,e,j,b,hi):
    n=X+32
    a=2*T+3
    # For low columns we may use all k >= 64 without splitting parity.
    k=2*n+e if hi else X+64
    if hi:
        # j is n minus the actual subscript.
        g=(e+h+1)//2
        f=(e+h)//2
        q0=fac(2*b+2)//fac(e+h+2*j)
        q=R(q0)
        for i in range(1-j,2): q*=n+i
        for i in range(g): q*=a+2*(n+i)
        for i in range(-1-b,g-j): q*=a+2*(2*n+i)
        for i in range(-j,f): q*=a+1+2*(n+i)
        for i in range(-2*j,f-j): q*=a+1+2*(2*n+i)
    else:
        q=R(fac(b)//fac(j))
        for i in range(1+h-2*j,2): q*=k+i
        for i in range(-1,h): q*=a+k+i
        for i in range(-1,h+2*j): q*=a+k+i
        for i in range(j,b):q*=a+1+2*i
        for i in range(2*j,2*b):q*=a+1+2*i
    return q

def sumcol(d,b,hi,e=0):
    k=2*(X+32)+e if hi else X+64
    result=R.zero
    for h in [-1,0]:
        c=R.zero
        if hi:
            jj=range(-((e+h)//2),d-e+(e-h)//2+1)
            q=2**(b-d)
        else:
            jj=range(d+1)
            q=2**d
        for i in jj:
            j=d-e-i if hi else d-i
            c += expand(h,e,i,b,hi)*expand(-h,e,j,b,hi)
        result += (k+1 if h==0 else -k)*c*q
    return result

def run():
    stamp=monotonic()
    for e in [0,1]:
        p=[]
        for b in range(3,16):
            p.append(check(sumcol(b,b,True,e),('top',e,b)))
        for j in ([1] if not e else [0,2]):
            a=sumcol(j+1,j+1,True,e)
            b=sumcol(j,j+1,True,e)
            p.append(check(a,('top head',e,j)))
            p.append(check(a+b,('top sum',e,j)))
        if not e:p.append(check(sumcol(0,0,True,e),'even last'))
        print('top',e,len(p),sum(p),round(monotonic()-stamp,2),flush=True)
    a,b,c=[sumcol(i,2,False) for i in range(3)]
    check(a,'low0');check(c,'low2')
    bad=sorted({j for (i,j),u in b.items() if u<0})
    for j in bad:
        f,g,h=([R.from_dict({(i,0):v for (i,l),v in q.items() if l==j})for q in [a,b,c]])
        check(4*f*h-g**2,('det',j))
    print('low 0-2',bad,flush=True)
    p=[]
    for b in range(3,16):
        p.append(check(sumcol(b,b,False),('low',b)))
    print('low',len(p),sum(p),round(monotonic()-stamp,2),flush=True)
if __name__=='__main__':run()
"""Exploratory necessary constraints for simultaneous binary columns.
No 11 forces 0<theta<2/3 and F(theta)<10/9.
All carry inequalities here are one-sided relaxations of the exact equations.
"""
import pycosat
from itertools import product
from time import perf_counter


def parts(n):
    """Ordered counts of shifts a, s, t, ... with a=2**s+r1, etc."""
    if not n:
        yield ()
    for i in range(1,n+1):
        for u in parts(n-i):
            yield (i,)+u


def kids(u):
    # A term already at N+k*a+l*s+... is translated *in addition*
    # to all existing shifts.  In particular N+a+s still has an a term.
    out=[]
    for i,c in enumerate((1,)+u):
        v=list(u)
        if i==len(v):
            v.append(1)
        else:
            v[i]+=1
        out.append((tuple(v),c))
    return out


class Problem:
    def __init__(self,extra=()):
        self.ids={}
        self.cl=[]
        self.extra=extra
        self.bit={}
    def var(self,*k):
        return self.ids.setdefault(k,len(self.ids)+1)
    def row(self,u,j):
        if (u,j) not in self.bit:
            x=self.var("b",u,j)
            self.bit[u,j]=x
            for i in (j-1,j+1):
                if (u,i) in self.bit:
                    self.cl.append([-x,-self.bit[u,i]])
        return self.bit[u,j]
    def stop(self):
        for word in self.extra:
            for (u,j) in self.bit:
                if all((u,j+i) in self.bit for i in range(len(word))):
                    self.cl.append([(1-2*int(c))*self.bit[u,j+i] for i,c in enumerate(word)])
    def equation(self,u,Q,left,right,r,no11=True):
        last={}
        S=sum(d for v,d in Q)
        for j in range(left,right+1):
            t=j+r
            if no11:
                lo=min(0,2*t)//3+1
                hi=(6*max(0,t)+6*S+10-1)//9
                if t<0:
                    hi=(6*S*(1<<(-t))+10-1)//(9*(1<<(-t)))
            else:
                lo=min(0,t)+1
                hi=max(0,t)+1+S
            now={p:self.var("p",u,j,p) for p in range(lo,hi+1)}
            self.cl.append(list(now.values()))
            if j>left:
                terms=([(u,t)] if t else [])+Q
                for bits in product(range(2),repeat=len(terms)):
                    h=sum(b*d for (v,d),b in zip(terms,bits))
                    mask=[(1-2*b)*self.row(v,j) for (v,d),b in zip(terms,bits)]
                    for p,V in last.items():
                        q=2*p-h
                        self.cl.append([-V]+mask+([now[q]] if q in now else []))
            last=now
    def solve(self,limit=2000000,verbose=False):
        self.stop()
        start=perf_counter()
        s=pycosat.solve(self.cl,prop_limit=limit)
        name=s if isinstance(s,str) else "sat"
        elapsed=round(perf_counter()-start,3)
        print(name,len(self.ids),len(self.cl),elapsed,flush=True)
        if verbose and name=="sat":
            cols=sorted({u for u,j in self.bit},key=lambda u:(sum(u),u))
            for u in cols[:verbose]:
                J=sorted(j for v,j in self.bit if v==u)
                print(u,min(J),''.join(str(int(s[self.bit[u,j]-1]>0)) for j in J))
        return name


def tower(h,left=-6,right=7,r=(),extra=(),limit=2000000,verbose=False):
    P=Problem(extra)
    for n in range(h):
        for u in parts(n):
            shift=sum(r[i-1] if i<=len(r) else 0 for i in u)
            P.equation(u,kids(u),left,right,shift)
    return P.solve(limit,verbose)


def shifted(h,s,left,right,r=0,limit=2000000,extra=(),verbose=False):
    P=Problem(extra)
    # The x,y,z,... columns at times N+k*a+j. Use a=2^s+r.
    def shiftedrow(u,j):
        if len(u)>1:
            return Problem.row(P,u[:1],j+s)
        return Problem.row(P,u,j)
    P.row=shiftedrow
    for k in range(h):
        P.equation((k,),[((k+1,),1)]+([((k,1),k)] if k else []),left,right,k*r)
    return P.solve(limit,verbose)


if __name__=="__main__":
    for h in range(3,6):
        print("ordered shift counts",h)
        tower(h,verbose=8 if h==5 else 0)

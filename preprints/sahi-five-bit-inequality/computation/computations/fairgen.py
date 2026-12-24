from itertools import permutations,product,combinations
from collections import Counter
from math import comb,factorial,prod
from time import perf_counter
from functools import lru_cache
import sys
N=5
perms=list(permutations(range(N)))
maps0=[tuple(sum(1<<r[i]for i in range(N) if x>>i&1)for x in range(32))for r in perms]
def antichain(start=1,A=()):
 yield A
 for x in range(start,32):
  if all(x&y!=y for y in A):yield from antichain(x+1,A+(x,))
def partitions(a,k,t=0):
 if k==0:yield ();return
 for b in partitions(a,k-1):
  for i in range(len(b)):
   yield b[:i]+(b[i]|a[k-1],)+b[i+1:]
  yield b+(a[k-1],)
def permuted(a,images):
 return tuple(sum(1<<images[j] for j in range(len(images)) if x>>j&1) for x in a)
def images(A):
 for p in maps0:
  B=tuple(p[j]for j in A)
  if sorted(B)==list(A):yield tuple(A.index(x)for x in B)
def families(show=False):
 seen=set()
 for A in antichain():
  m=len(A)
  if m<3 or A in seen:continue
  seen.update(tuple(sorted(p[t]for t in A))for p in maps0)
  T=tuple(images(A))
  eq=set()
  bits=[1<<i for i in range(m)]
  for b in partitions(bits,m):
   n=len(b)
   if n<3:continue
   c=tuple(sorted(b))
   if c in eq:continue
   orb={tuple(sorted(permuted(b,I)))for I in T}
   eq.update(orb)
   groups=tuple(tuple(A[i]for i in range(m)if x>>i&1)for x in b)
   yield groups,len(orb)*120//len(T)
def degs(g):
 return tuple(sum(any(x>>i&1 for x in t)for t in g)for i in range(N))
def write():
    check=Counter();counts=Counter()
    rows=sorted((len(g),g,o)for g,o in families())
    for n,g,o in rows:
        ds=degs(g)
        if n>10 or any(d>6 for d in ds)or prod(d+1 for d in ds)>16807:raise ArithmeticError(ds)
        check[n]+=o;counts[n]+=1
        print(n,o,*[sum(1<<t for t in block)for block in g])
    if [check[k]for k in range(3,11)]!=[528800,703905,436266,140834,24710,2335,110,2]:raise ArithmeticError(check)
    print(0)
if __name__=='__main__':write()

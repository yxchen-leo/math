from verify import histories
def seq(v):
 return [v[0]]+[sum((-1)**(i-j)*comb(i+j-1,i-j)*v[j] for j in range(1,i+1)) for i in range(1,len(v))]
from math import comb
def mask(N,M,h,j):
 for a in range(-1,2):
  b=a+N-M
  if abs(b)<=1:
   d=h+j-N-a
   yield 3+N-abs(d),comb(2,1+a)*comb(2,1+b)
 if N==M==0:yield 4,-1
def val(x):
 f={}
 def coef(t,n,h):
  if t<0 or n<0 or h<0 or h>n:return 0
  if t==0:return int(n==0)
  if n>t+1:return 0
  if (t,n,h) in f:return f[t,n,h]
  c=0
  for i in range(max(0,n-2),n+3):
   for j in range(i+1):
    for r,k in mask(n,i,h,j):
     c+=k*coef(t-r,i,j)
  # (1-q)^2(1-q²)=1-2q+2q³-q^4
  c+=2*coef(t-1,n,h)-2*coef(t-3,n,h)+coef(t-4,n,h)
  if n==0: c+={1:-2,3:2,4:-1}.get(t,0)
  f[t,n,h]=c
  return c
 return [1,1,0]+[sum((i-j+1)*coef(j,0,0) for j in range(i+1)) for i in range(x-2)]
if __name__=='__main__':
 n=40
 a=val(n)
 b=seq([p[0,0,0] for p in histories(n)])
 if a!=b:raise AssertionError("coefficient mismatch")
 print("PASS: transformed walk recurrence agrees through q^%d"%n)

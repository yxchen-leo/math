from array import array
import sys,math
n=int(sys.argv[1])
a=array('I',[0])*(n+3)
c=array('I',[0])*(n+3)
d=array('I',[0])*(n+3)
b=array('I',[0])*(n+3)
M=0;h=0;active=0;mx=0;oddmx=0;fail=0
reports={int(10**(i/2)) for i in range(4,17)} | {n}
for i in range(1,n+1):
    v=1 if i==1 else c[a[i-1]] if i%2 else a[a[i-1]]
    a[i]=v;c[v]+=1
    if i%2:
        b[v]+=1;h=max(h,v)
    else:
        if d[v]==0:active+=1
        d[v]+=1;mx=max(mx,v)
    M=max(M,c[v])
    if v>=3 and c[v]>=v*v and c[v]*a[v]**2>v**2*c[a[v]]:
        fail+=1
        if fail<5:print('quadratic violation',i,v,c[v])
    if i in reports:
        tops=sorted(zip(c[1:mx+1],range(1,mx+1)),reverse=True)
        print(i,M,h,mx,active, 'odd',max(b[1:h+1]), 'f',list(a[1:21]) if i==100 else '', 'peak',[(j,k) for k,j in tops[:6]], 'miss', sum(1 for k in c[1:h+1] if not k), 'gaps', [(j,k,d[j]) for k,j in tops[-3:]],'ratio',round(c[1]/mx,3))
print('fail',fail,'density',active/mx,'miss odds',sum(1 for j in range(1,mx+1) if d[j]==0 and j%2))
for j in range(1,min(21,mx+1)):
 print(j,a[j],c[j],d[j],b[j],round(c[j]/c[1],4))

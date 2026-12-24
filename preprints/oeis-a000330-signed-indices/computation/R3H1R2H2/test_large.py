"""Independent parameter and regression checks for the large-prime engine."""
from check import *
def compare(row,exact=False):
    a=run(*row,1)
    b=run(*row,1,program=large)
    f=detected(a)
    assert f==detected(b) and a.splitlines()[-1]==b.splitlines()[-1],(row,a[-320:],b[-320:])
    if exact:assert brute(*row)==f
    return len(f)

if __name__=='__main__':
    assert __debug__
    count=0
    for n in (1,2,3,4,5,11,12,13,25,41,46,61,103,115,204,309,1012,5323,8782):
        count+=compare((n,2,144,0,150,13,70,1,2500),True)
        count+=compare((n,23,312,3,116,19,59,11,850),True)
    print('small cases 38, positives',count)
    for row in known:
        n,*z=row
        a,b,c=sorted(abs(2*v+1)for v in z)
        t=c-b
        p=lpf(t)
        args=n,t-1,t+1,0,150,p-1,p+2,1,2*a
        assert compare(args)>0
        assert validate(row) in detected(run(*args,1,program=large))
        print('large control',n,'largest prime',p,'OK')
    for n in (5323,8782):
        for sub in [(1300000,3100000,0,150,2311,2000000,1,1000000000),
                    (2000000000,2005000000,7,22,50003,1523900,1,101000000000),
                    (600000000000,600000150000,3,74,1000001,2000000,1,100000000000000)]:
            t=time.monotonic()
            count=compare((n,*sub))
            print('CRT agreement',n,sub[0],round(time.monotonic()-t,2),'s',count,'hits',flush=True)

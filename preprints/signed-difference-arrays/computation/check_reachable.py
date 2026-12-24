"""Python 3.10+. Exact tests and explicit witnesses. No third-party packages."""
from collections import Counter
from itertools import product
from math import isqrt, prod
from pathlib import Path
from hashlib import sha256
import json

def check_local(a,p,k,r,T):
    mod = p**k
    units = range(1,mod,p**r)
    choices = Counter({a:1})
    plain = list(a)
    for _ in range(T):
        plain = [(b-c)%mod for c,b in zip(plain,plain[1:])]
        nxt = Counter()
        for row,n in choices.items():
            for u in product(units,repeat=len(row)-1):
                nxt[tuple(t*(b-c)%mod for t,c,b in zip(u,row,row[1:]))] += n
        choices = nxt
    def v(n):
        return next((j for j in range(k) if n%p**(j+1)),k)
    vals = [v(b-c) for c,b in zip(a,a[1:])]
    step = [p**min(k,r+min(vals[j:j+T])) for j in range(len(plain))]
    assert len(set(choices.values()))==1
    assert len(choices)==prod(mod//step[j] for j in range(len(plain)))
    for y in choices:
        assert all((b-c)%s==0 for b,c,s in zip(y,plain,step))
    return sum(choices.values()),len(choices)

def tau(n):
    a=[0]*n
    for d in range(1,n+1):
        for j in range(d-1,n,d):a[j]+=1
    return a

def target_signs(values,target,k):
    d=2**(k-1)
    r=(sum(values)-target)%(2*d)
    assert r%2==0
    where={0:()}
    for i,b in enumerate(values):
        if b&1:
            for s,l in tuple(where.items()):
                where.setdefault((s+b)%d,l+(i,))
            if len(where)==d:break
    assert len(where)==d
    flips=set(where[r//2])
    eps=[-1 if i in flips else 1 for i in range(len(values))]
    return [-s*t for s,t in zip(eps,eps[1:])]+[eps[-1]]

def witness(N,T,k,d):
    adj=2**k
    B=1
    while B*B<=16*N:B*=2
    assert B*(adj//2-1)<=T<N
    a=tau(N)
    parity=[int(isqrt(v)**2==v) for v in range(1,N+1)]
    assert [v%2 for v in a]==parity
    # Lucas's formula without iterating the array.
    masks=[b for b in range(T+1) if (b&T)==b]
    expected=[sum(parity[j+b] for b in masks)%2 for j in range(N-T)]
    target=[(d*p+2*((j*j+3*j+1)//2 if d<0 else 0))%adj for j,p in enumerate(expected)]
    # Fixed boundary columns to the right of the last output have all + signs.
    signs=[bytearray(N-s) for s in range(1,T+1)]
    counts=[]
    for j in reversed(range(N-1)):
        h=min(T,N-j-1)
        if j<N-T:
            b=[a[j+1]-a[j]]+prev[1:h]
            count=sum(z&1 for z in b[1:])
            assert count>=T//B
            counts.append(count)
            uu=target_signs(b,target[j],k)
        else:uu=[1]*h
        col=[a[j]]
        for s,u in enumerate(uu):
            signs[s][j]=int(u<0)
            y=a[j+1] if s==0 else prev[s]
            col.append(u*(y-col[-1])%adj)
        if j<N-T:assert col[-1]==target[j]
        prev=col
    # Replay by rows, using signed integers, no reduction at intermediate steps.
    row=a
    greedy=a
    for flags in signs:
        row=[(1-2*s)*(y-x) for s,x,y in zip(flags,row,row[1:])]
        greedy=[abs(y-x) for x,y in zip(greedy,greedy[1:])]
    assert [v%adj for v in row]==target
    assert [v%2 for v in greedy]==expected
    return dict(N=N,T=T,B=B,k=k,d=d,outputs=N-T,odd_terms_min=min(counts),
                odd_terms_bound=T//B,ones=sum(expected),row_start=target[:23],
                absolute_start=greedy[:23],sign_schedule_sha256=sha256(b''.join(signs)).hexdigest())

def main():
    tests=[]
    for p,k,r,N,T in [(2,2,1,5,3),(2,3,1,3,2),(2,3,2,3,2),(3,2,1,3,2),(2,2,2,3,2)]:
        total=count=out=0
        for a in product(range(p**k),repeat=N):
            n,o=check_local(a,p,k,r,T)
            count+=1
            total+=n
            out+=o
        tests.append(dict(p=p,k=k,r=r,N=N,T=T,inputs=count,schedules=total,distinct_pairs=out))
    cases=[witness(*args) for args in [(90,64,2,3),(180,109,2,-1),(400,384,3,5),
            (640,445,3,-1),(2048,1792,4,7),(1877,1805,4,-1)]]
    data=dict(local_image=tests,signed_differences=cases)
    report=json.dumps(data,ensure_ascii=False,indent=2)+'\n'
    Path(__file__).with_name('reachable_data.json').write_text(report,encoding='utf8')
    print('exact images',sum(t['inputs']for t in tests),'arrays and',sum(t['schedules']for t in tests),'input/schedule pairs')
    print('verified',[(c['N'],c['T'],c['k'],c['outputs'],c['odd_terms_min']) for c in cases])
if __name__=='__main__':main()

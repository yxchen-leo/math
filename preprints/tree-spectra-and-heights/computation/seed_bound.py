"""A351871: explicit dyadic seed threshold, and optional exact small graph.

This graph keeps necessary direction, determinant and prime-support data.
A cycle here need not be a cycle of the original recurrence.
"""
import argparse
from collections import defaultdict, deque
from math import gcd, isqrt


def growth(s,t):
    k=32*(s-1)+t+1
    G=(t+2*k+3)**2
    W=(s+1)*(G+1)+4
    return k,G,W


def tail(s,t):
    W=growth(s,t)[2]
    B=2**(16*(s+1))
    return 4*8*(B+B*B)*(W+1)**(5*s)<2**(t-1)


def threshold(s):
    if type(s)!=int or s<1:
        raise ValueError("support bound must be a positive integer")
    low=40*s-1
    high=low+1
    while not tail(s,high):
        low,high=high,2*high
    while high-low>1:
        m=(high+low)//2
        if tail(s,m):
            high=m
        else:
            low=m
    return high,growth(s,high)[2]


def factors(x):
    x=abs(x)
    if x==0:
        raise ValueError("zero determinants are excluded")
    S=set()
    d=2
    while d*d<=x:
        if x%d==0:
            S.add(d)
            while x%d==0:
                x//=d
        d=3 if d==2 else d+2
    if x>1:
        S.add(x)
    return frozenset(S)


def divisors(g):
    for i in range(1,isqrt(g)+1):
        if g%i==0:
            yield i
            if i*i<g:
                yield g//i


def next_rows(row,s):
    a,b,z,seen=row
    for e in divisors(gcd(a+b,abs(z))):
        q=(a+b)//e
        w=e*b-z//e
        if not w:
            continue
        # e divides z, whose prime support has already been included.
        S=seen|factors(w)
        if len(S)<=s:
            yield (b,q,w,S)


def graph(s,H,Z,limit=100000):
    if min(s,H,Z,limit)<1 or H<2:
        raise ValueError("expected positive bounds, with H>=2")
    todo=deque()
    rows=set()
    outgoing=defaultdict(list)
    indegree=defaultdict(int)
    def add(row):
        if row not in rows:
            if len(rows)>=limit:
                raise OverflowError("state limit reached: no completeness conclusion")
            rows.add(row)
            todo.append(row)
    for a in range(1,H):
        for b in range(1,H+1-a):
            if gcd(a,b)>1:
                continue
            for z in range(1,Z+1):
                S=factors(z)
                if len(S)<=s:
                    add((a,b,z,S))
                    add((a,b,-z,S))
    seeds=len(rows)
    reached=set()
    while todo:
        row=todo.popleft()
        for child in next_rows(row,s):
            a,b,z,S=child
            if gcd(a,b)!=1 or not factors(z)<=S:
                raise ArithmeticError("transition check failed")
            add(child)
            outgoing[row].append(child)
            indegree[child]+=1
    queue=deque(row for row in rows if not indegree[row])
    while queue:
        row=queue.popleft()
        reached.add(row)
        for child in outgoing[row]:
            indegree[child]-=1
            if not indegree[child]:
                queue.append(child)
    return dict(s=s,H_seed=H,Z_seed=Z,seeds=seeds,states=len(rows),
                edges=sum(map(len,outgoing.values())),acyclic=len(reached)==len(rows),
                max_H=max(a+b for a,b,z,S in rows),max_Z=max(abs(z) for a,b,z,S in rows))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("s",type=int)
    parser.add_argument("--small",nargs=2,type=int,metavar=("H","Z"))
    parser.add_argument("--limit",type=int,default=100000)
    args=parser.parse_args()
    try:
        t,w=threshold(args.s)
        print(f"Guaranteed seed for support <= {args.s}: H <= 2^{t}, abs(z) <= 2^{w}")
        if args.small:
            print("Independent restricted experiment; only the displayed seed box was searched.")
            print(graph(args.s,*args.small,args.limit))
    except (ValueError,OverflowError) as e:
        parser.error(str(e))


if __name__=="__main__":
    main()

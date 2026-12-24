"""Small diagnostic for estimating the usefulness of different searches.
No verification is performed. For proofs run audit.py or join.py.
"""
from join import union,records,Fraction
import sys
from collections import defaultdict
def solve(paths,limit=4,lower=0,upper=500):
    coll=defaultdict(list)
    for path in paths:
        for U,r,a,H,J,bans in records(path):
            if lower<=r<upper:coll[r].append(bans)
    total=[[0]*limit for _ in (0,1)]
    for r,c in coll.items():
        prev=[]
        x=0
        for i in range(limit):
            if c:
                x,j=max((union(prev+[b]),j)for j,b in enumerate(c))
                prev.append(c.pop(j))
            total[r%2][i]+=float(x)
    print(paths,'residues',len(coll),total,
          [(x+y)/(upper-lower) for x,y in zip(*total)],flush=True)
if __name__=='__main__':
    solve(sys.argv[1:])


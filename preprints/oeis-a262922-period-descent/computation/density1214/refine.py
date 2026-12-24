"""Build prioritized lift lists for the discovery program.
The verification uses separate code, with no assumptions about our rankings."""
from collections import defaultdict,Counter
from fractions import Fraction
from pathlib import Path
from audit import records,next_power,require
from join import union
import sys
U=45045
q=17
W=2*U
HERE=Path(__file__).parent
def conditional(boxes,r,P=q):
    m=next_power(P,U)
    return [[(p,v) for p,v in b if p!=P] for b in boxes if (P,r%m) not in b]

def write_lists(src,extra,lo,end,dst):
    choices=defaultdict(list)
    for u,r,a,H,J,bans in records(src):
        require(u==U and lo<=r<=end)
        choices[r].append((a,H,J,bans))
    for r in range(lo,end+1):
        if r in extra:
            b=[x[3] for x in choices[r]]
            t=extra[r]
            if union(b+[t[3]])>union(b)+Fraction(1,250):choices[r].append(t)
    stats=Counter()
    with (dst/f'bases-{lo}.txt').open('w') as o, (dst/f'a-{lo}.txt').open('w') as a0,\
         (dst/f'b-{lo}.txt').open('w') as b0,(dst/f'c-{lo}.txt').open('w') as c0:
        print(f'# U={U}',file=o)
        for r in range(lo,end+1):
            boxes=[x[3] for x in choices[r]]
            for a,H,J,bans in choices[r]:
                print(r,a,H,J,'-','-',*(f'{p}:{v}' for p,v in sorted(bans)),file=o)
            # union on all conditional residues can use a 5-bit mask
            probs={}
            pr=union(boxes)
            stats['sum']+=float(pr)
            if pr>=1:continue
            for k in range(q):
                rr=r+k*W
                mask=tuple((q,rr%q) not in x for x in boxes)
                if mask not in probs:probs[mask]=union(conditional(boxes,rr))
                s=probs[mask]
                if s>=Fraction(3,5):continue
                seeds=[x[0]//2 for x,t in zip(choices[r],mask) if not t]
                if pr>s+Fraction(1,10) or (pr>s and s<pr/2):
                    f=a0;stats['a']+=1
                elif not boxes:
                    f=b0;stats['b']+=1
                elif s<Fraction(9,25):
                    f=c0;stats['c']+=1
                else: continue
                print(rr,len(seeds),*seeds,file=f)
    print(lo,stats,flush=True)
if __name__=='__main__':
    base,dst=map(Path,sys.argv[1:3])
    extras={r:(a,H,J,b) for u,r,a,H,J,b in records(HERE/'sieve.txt.gz') if u==U}
    for lo in range(int(sys.argv[3]),int(sys.argv[4]),3000):
        end=min(lo+2999,2*U-1)
        path=base/f'{lo}.txt'
        require(path.read_text().strip().splitlines()[-1].startswith(f'# end {end} '))
        write_lists(path,extras,lo,end,dst)

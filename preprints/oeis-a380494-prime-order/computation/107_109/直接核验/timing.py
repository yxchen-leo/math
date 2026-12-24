"""Count unvisited multiples below each target directly from the heights."""
import json
from math import gcd, lcm
from itertools import combinations
from pathlib import Path
from verify import check_row,require

HERE = Path(__file__).resolve().parent
X = 899_999_999_899
Y = 999_999_999_999

def missing(h,d,target):
    """Compute the number of unused multiples strictly below target."""
    require(target % d == 0, "target must be a multiple")
    hi = target//d-1
    lo = min(hi,h[d]//d)
    ends = {e:min(hi,h[e]//d) for e in range(2,len(h)) if h[e]//d>lo}
    cuts = sorted({lo,hi,*ends.values()})
    total = 0
    for a,b in zip(cuts,cuts[1:]):
        steps = {e//gcd(d,e) for e,u in ends.items() if u>=b}
        minimal = sorted(m for m in steps if not any(m!=q and m%q==0 for q in steps))
        # Expand the product of (1 - [m divides k]). Zero counts for
        # lcms exceeding b can be omitted, including all their descendants.
        poly = {1:1}
        for m in minimal:
            for q,v in list(poly.items()):
                z = lcm(q,m)
                if z<=b:
                    poly[z] = poly.get(z,0)-v
            poly = {q:v for q,v in poly.items() if v}
        piece = sum(v*(b//q-a//q) for q,v in poly.items())
        require(0<=piece<=b-a,"inconsistent interval")
        total+=piece
    return total

def available(h,k):
    return k>1 and not any(k<=h[e] and k%e==0 for e in range(2,len(h)))

def following(h,d):
    x=h[d]+d
    while not available(h,x):
        x+=d
    return x

def summarize(row):
    n,x,d,e=row[:4]
    h=row[124:]
    a=missing(h,61,X)
    b=missing(h,63,Y)
    print(n,"H61",h[61],"H63",h[63],"missing61",a,"missing63",b,
          "next61",following(h,61),"next63",following(h,63))
    return a,b

def main():
    rows=[json.loads(s) for s in (HERE/"checkpoints.jsonl").read_text(encoding="ascii").splitlines()]
    for row in rows:check_row(row)
    t,final=rows[-2:]
    require(final[1:4]==[X,107,61],"critical step missing")
    print("All statements below use the verified checkpoint states.")
    a,b=summarize(t)
    c,f=summarize(final)
    require(c==0 and f>0,"target coverage check")
    n=final[0]
    require(following(final[124:],107)==107,"expected 107")
    print("Steps from penultimate checkpoint to first 107",n+1-t[0])
    print("New 61 outputs",final[4+61]-t[4+61])
    print("New 63 outputs",final[4+63]-t[4+63])
    print("After the first 107, driver 63 needs at least",f+1,"more steps to choose",Y)
    require(t[0]==335_000_000_000 and t[185]==898_373_396_225,"timing checkpoint")
    high={e:z for e,z in enumerate(t[124:]) if z>t[185]}
    require(set(high)=={52,55,58,64,104} and min(high.values())>X,"active drivers")
    lo,hi=t[185]//61,X//61-1
    mods=(52,55,58,64)
    terms=[]
    for count in range(5):
        terms.append(sum(hi//lcm(*g)-lo//lcm(*g) for g in combinations(mods,count)))
    print("High drivers",high)
    print("Inclusion-exclusion",terms)
    require(sum((-1)**i*v for i,v in enumerate(terms))==a==24878709,"61 count")
    require(final[4+61]-t[4+61]==a+1,"enough calls of 61")
    require(all(e%2==0 or e%5==0 for e in high),"reserve")
    j=158730158
    require(900000000000<63*(14285714290+1) and
            63*(14285714290+10*(j-1)+9)<Y,"reserve endpoints")
    require(4*j==634920632 and n+1-t[0]<4*j,"position gap")
    print("Reserved below Y",4*j,"margin over steps to 107",4*j-(n+1-t[0]))

if __name__=="__main__":main()

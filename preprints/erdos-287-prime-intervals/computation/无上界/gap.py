"""Independent arithmetic for the constrained gap in the 1037-digit example."""
from big_pair import M, T, B, D, prime_by_proth, primes
from probe import V_mod
from math import gcd
import argparse
from pathlib import Path

q=(M*T<<B)+1
p=2*q-1
r=1410*q-1
base=1<<17


def U(d,n,m):
    # Square-and-multiply from the low bit (unlike probe.V_mod).
    a,b=1,0
    g,h=1,1
    while n:
        if n&1:
            a,b=(a*g+d*b*h)%m,(a*h+b*g)%m
        g,h=(g*g+d*h*h)%m,2*g*h%m
        n//=2
    return b


def blocks(check=True):
    ps=primes(100000)
    total=0
    def entry(n):
        nonlocal total
        c=next((v for v in ps if n%v==0),0)
        if c:
            assert 1<c<base and c<n and n%c==0
        else:
            if check:
                assert pow(2,n-1,n)!=1,n
            total+=1
        return c
    rows=[]
    assert (2*q+1)%3==0
    for start in range(2,705,20):
        stop=min(705,start+20)
        ns=[2*i*q+s for i in range(start,stop) for s in (-1,1)]
        code=sum(entry(v)*base**i for i,v in enumerate(ns))
        rows.append((start,stop,code))
    assert sum(2*(b-a) for a,b,_ in rows)==1406
    return rows,total


def lean_data(rows):
    def part(i):
        a,b,code=rows[i]
        return f'private theorem b{i} : Checked q {a} {b} :=\n  check_sound q {a} {b-a} {code} (by decide +kernel)'
    def fold(a,b):
        if a+1==b:
            return f'b{a}'
        t=(a+b)//2
        return f'(chain {fold(a,t)} {fold(t,b)})'
    return '\n\n'.join(part(i) for i in range(len(rows)))+ \
        '\n\ntheorem whole : Checked q 2 705 :=\n  '+fold(0,len(rows))+'\n'


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--write-data',type=Path)
    args=ap.parse_args()
    k=M*T
    assert q==prime_by_proth(k,B,D)
    assert p==prime_by_proth(k,B+1,D)
    assert V_mod(q,D,p)==0 and V_mod(q,D,p*p)!=0
    assert r+1==1410*q and r<(q-1)**2
    assert U(3,r+1,r)==0 and gcd(U(3,1410,r),r)==1
    assert V_mod(q,D,r)!=0
    assert V_mod(q,873,p)!=0 and V_mod(q,873,r)==0 and V_mod(q,873,r*r)!=0
    assert U(1746,2*q,r)==0
    assert U(2*D,2*q,p*p)==(2*V_mod(q,D,p*p))%(p*p)
    rows,n=blocks()
    print('The next prime in the two residue classes is 1410*q-1.')
    print(1407-n,'small factors,',n,'Fermat failures,',len(rows),'intervals.')
    print('p exactly divides V, r does not divide V, gap = 1408*q.')
    print('For j=873, r exactly divides V and p does not divide V.')
    if args.write_data:
        args.write_data.write_text(lean_data(rows),encoding='utf-8')
    else:
        raw=Path(__file__).with_name('GapData.lean').read_text(encoding='utf-8')
        assert lean_data(rows) in raw
        print('GapData.lean tables agree.')


if __name__=='__main__':
    main()

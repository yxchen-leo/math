"""Two finite enumerations for S(y)=n, n=2u. Python 3.10+, standard library only.
No floating-point comparisons enter the count or the tests of inequalities.
"""
import argparse
import json
import math
from array import array
from pathlib import Path

def weights(n):
    # The first prime dividing a composite i contributes once, leaving i/p.
    least = array("I", [0])*(n+1)
    val = array("I", [0])*(n+1)
    for p in range(2, n+1):
        if not least[p]:
            least[p] = p
            for j in range(p*p, n+1, p):
                if least[j] == 0:
                    least[j] = p
        val[p] = least[p]+val[p//least[p]]
    return val, least

def trial_sopfr(n):
    ans, k = 0, 2
    while k*k <= n:
        while n % k == 0:
            n //= k
            ans += k
        k += 1
    return ans + (n if n > 1 else 0)

def top_power(n, a, b):
    # floor((n/2)**(a/b)), for b<=a<=2*b
    left, right = 0, (n*n)//4+1
    c = n**a
    while right-left > 1:
        mid = (left+right)//2
        if mid**b * 2**a <= c:
            left = mid
        else:
            right = mid
    return left

def factor_enum(n, x, a, b, val, least):
    assert n >= 10 and b<=a<=2*b
    end = top_power(n, a, b)
    # Any solution has a unique largest prime value p>=u by Section 4.
    # y=p*m and p=n-S(m) so m <= end/u, no exclusions for equal largest factors.
    for m in range(1, (2*end)//n+1):
        p = n-val[m]
        y = m*p
        if 2*p >= n and y <= end and least[p] == p and math.gcd(y, x) == 1:
            yield y

def check(K, val, least):
    # Direct trial division of every y, including the endpoints.
    bysum = [[] for _ in range(2*K+1)]
    for y in range(1, K*K+1):
        n = trial_sopfr(y)
        if 10 <= n <= 2*K:
            bysum[n].append(y)
    checked = 0
    for n in range(10, 2*K+1):
        for a,b in [(2,1),(11,6),(5,3),(3,2),(1,1)]:
            for x in [1,2,3,5,6,30,210,1617,n]:
                want = [y for y in bysum[n] if 2*y>=n and y**b * 2**a <= n**a and math.gcd(x,y)==1]
                got = sorted(factor_enum(n,x,a,b,val,least))
                if got != want:
                    raise ArithmeticError((n,x,a,b,want,got))
                checked += 1
    return checked

def sizes(u,least):
    x,f = 1,1
    yield x,f
    for p in range(2, 400):
        if p == least[p]:
            if p*x>u**8:
                break
            x*=p
            f*=p-1
    yield x,f

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--K',type=int,default=512)
    parser.add_argument('--powers',type=int,default=6)
    parser.add_argument('--out',type=Path,default=Path('samples.json'))
    args=parser.parse_args()
    if not 3<=args.powers<=7 or not 10<=args.K<=5000:
        raise ValueError('Choose 3..7 and 10..5000.')
    val,least=weights(2*max(args.K,10**args.powers))
    data=dict(direct_through_y=args.K**2,
              checked_parameter_choices=check(args.K,val,least),counts=[])
    for i in range(2,args.powers+1):
        u=10**i
        for x,phi in sizes(u,least):
            for a,b in [(2,1),(11,6),(5,3)]:
                count=upper=0
                cap=top_power(2*u,a,b)
                for y in factor_enum(2*u,x,a,b,val,least):
                    count+=1
                    upper+=int(1024*y>=cap)
                data['counts'].append(dict(u=u,x=x,phi=phi,exponent=f'{a}/{b}',cap=cap,
                                            count=count,count_above_cap_over_1024=upper,
                                            scaled_for_display=round(count*x*math.log(u)/phi/u**(a/b-1),6)))
    args.out.write_text(json.dumps(data,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
    print(data['checked_parameter_choices'],len(data['counts']))
if __name__=='__main__':
    main()

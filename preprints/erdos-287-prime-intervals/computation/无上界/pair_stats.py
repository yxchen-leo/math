"""Descriptive summaries. Exact counts, floating point comparisons to heuristics."""
from pathlib import Path
from math import exp, log, sqrt, prod
from pair_gaps import FILENAME,parse,primes


def prediction(a,b):
    # Simpson rule on [a,b]. Only used for descriptive ratios in the paper.
    n=4096
    t=(b-a)/n
    f=lambda x:2*0.6601618158468696/(log(x)*log(2*x-1))
    return t/3*(f(a)+f(b)+sum((2+2*(i%2))*f(a+i*t) for i in range(1,n)))


def table(file=FILENAME):
    r,s,h=parse(Path(file).read_text('ascii'))
    print('N, cumulative, inlast, max, start, avg_in_last, ratio, survival(.5,1,2,3)')
    for n,(count,last,m,a,_) in s.items():
        if n//2 not in s or n<10**4:
            continue
        num=count-s[n//2][0]
        mean=(n//2)/num
        hist={d:u-h[n//2].get(d,0) for d,u in h[n].items()}
        def more(x):
            return sum(u for d,u in hist.items() if d>x*mean)/num
        print(n,count,num,m,a,f'{mean:.3f}',f'{num/prediction(n//2,n):.7f}',
              *(f'{more(t):.6f}' for t in (.5,1,2,3)))
    print('Exponential survival:',*(f'{exp(-t):.6f}' for t in (.5,1,2,3)))
    limit=max(s)
    if limit>=10**9:
        hist={d:u-h[limit//2].get(d,0) for d,u in h[limit].items()}
        p=primes(2000000)
        base=13.5*prod((1-4/k)/(1-1/k)**4 for k in range(5,len(p)) if p[k])
        def series(d):
            f=base
            for j in range(5,2*d+2):
                if p[j]:
                    if d%j==0:
                        f*=1+2/(j-4)
                    elif (4*d*d-1)%j==0:
                        f*=1+1/(j-4)
            return f
        print('d, exact gap frequency, truncated S4(d), frequency/S4(d)')
        for d in range(6,127,6):
            v=series(d)
            print(d,hist[d],f'{v:.6f}',f'{hist[d]/v:.2f}')
    print('Record gaps',len(r),'last',r[-1])


if __name__=='__main__':
    import sys
    table(*sys.argv[1:])

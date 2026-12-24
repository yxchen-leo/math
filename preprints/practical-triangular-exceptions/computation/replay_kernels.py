"""Repeat the band calculation for the nonsquarefree branch of A373443.
Python 3.10+ and a C11 compiler. No external packages or files from the
original run are needed. See 可复算的非平方自由分支.md for the proof.
"""
from __future__ import annotations
from pathlib import Path
from functools import lru_cache
from hashlib import sha256
from math import isqrt, prod
from tempfile import TemporaryDirectory
import argparse
import json
import os
import subprocess
import time

ROOT = Path(__file__).resolve().parent

def require(v,*data):
    if not v:
        raise ArithmeticError(data)

def digest(lines):
    return sha256(''.join(str(k)+'\n' for k in lines).encode('ascii')).hexdigest()

PRIMES = tuple(p for p in range(3,4094,2)
               if all(p%j for j in range(2,isqrt(p)+1)))

def cells(W,N,M,sigma,flips):
    """Union a cell only if one row contains the entire closed cell."""
    require(M%2==0 and all(M%q==0 for q in flips))
    gap = max(M//2, M-sum(M//q for q in flips))
    bottom = 2*W**2
    step = 3*bottom//N
    require(step*N==3*bottom)
    left = max(0,-((bottom-2*gap**2)//step))
    right = min(N,(M*sigma-bottom)//step)
    if left>=right:
        return 0
    return 2**right-2**left

def moduli(W,factors):
    """Enumerate and test each dyadic multiple against the practical
    criterion directly. Each tuple is (prime, exact prime power)."""
    odd = prod(q for p,q in factors)
    base = 1<<max(1,((W//4-1)//odd).bit_length())
    while base*odd<=4*W:
        s = 2*base-1
        for p,q in factors:
            if p>s+1:
                break
            s *= (p*q-1)//(p-1)
        else:
            yield base*odd,s
        base*=2

def rules(W):
    """Sufficient masks for odd supports of size at most four."""
    masks={}
    primes=tuple(p for p in PRIMES if p<=251)
    require(len(primes)==53 and max(primes)**2<=W)
    def generate(start,factors,u,key):
        if factors:
            z=0
            powers=tuple(q for p,q in factors)
            for m,s in moduli(W,factors):
                z |= cells(W,256,m,s,powers)
            if z:
                masks[key]=masks.get(key,0)|z
        if len(factors)==4:
            return
        for i in range(start,len(primes)):
            p=primes[i]
            if p*u>2*W:
                break
            q=p
            while q*u<=2*W:
                generate(i+1,factors+((p,q),),q*u,key+2**i)
                if len(factors)>=2 or p>=41 or (p>=11 and q!=p):
                    break
                q *= p
    generate(0,(),1,0)
    lines=[str(len(masks))]
    for k,z in sorted(masks.items()):
        lines.append(' '.join(map(str,[k,*[(z>>(64*i))%(2**64) for i in range(4)]])))
    return ('\n'.join(lines)+'\n').encode('ascii')

def audit_residual(W,ns):
    """Rebuild the second cover with bitwise unions and exact arithmetic.
    All individual witnesses are checked by listing divisors of a prefix."""
    from fixed_kernels import positive,sigma
    good = {p:{i*i%p for i in range(1,(p+1)//2)}
            for p in PRIMES if p*p<=W}
    full = 2**2048-1
    @lru_cache(maxsize=140000)
    def record(pr,flips):
        ans=0
        for m,s in moduli(W,tuple((p,p) for p in pr)):
            ans |= cells(W,2048,m,s,flips)
        return ans
    def add(ps,r):
        if prod(ps)*(ps[0]+1)//2>4*W:
            return 0
        return record(ps,tuple(p for p in ps if r%p))
    def refine(r):
        A=[]
        mark=0
        for p,qr in good.items():
            if r%p and r%p not in qr:
                continue
            mark|=add((p,),r)
            if mark==full:
                return mark
            for j,q in enumerate(A):
                mark|=add((q,p),r)
                if mark==full:
                    return mark
                for t in A[:min(8,j)]:
                    if t*q*p*(t+1)>8*W:
                        break
                    mark|=add((t,q,p),r)
                    if mark==full:
                        return mark
            A.append(p)
        return mark
    incomplete=[]
    data=[]
    for r in ns:
        cover=refine(r)
        if cover==full:
            continue
        incomplete.append(r)
        require(r<32*W,r,W)
        lo=max(isqrt((16*W**2)//r),isqrt(W))+1
        hi=isqrt((64*W**2)//r)
        for t in range(lo|1,hi+1,2):
            n=(r*t*t-1)//8
            require(2*W**2<=n<8*W**2 and 8*n+1==r*t*t and t*t>W)
            j=(n-2*W**2)*2048//(6*W**2)
            if (cover>>j)&1:
                continue
            for k in range(100001):
                v=n-k*(2*k-1)
                require(v>0)
                a=positive(v)
                if a:
                    require(v%a==0 and v//a<=sigma(a)+1)
                    data.append((n,r,t,k,a))
                    break
            else:
                raise ArithmeticError((n,r,t))
    return incomplete,data

def compile_c(directory,name,cc,small):
    d=Path(directory)
    exe=d/(name+('.exe' if os.name=='nt' else ''))
    cmd=[cc,'-O3','-std=c11','-Wall','-Wextra','-Werror','-ftrapv']
    if small:
        cmd.append('-DSMALL_CRT')
        # Collection edition. Support Clang distributed with Lean on Windows.
        import shutil
        root = Path(shutil.which(cc) or cc).resolve().parents[1]
        headers = root / 'include' / 'clang'
        if os.name == 'nt' and (headers / 'stddef.h').is_file():
            cmd.extend(['--sysroot=' + str(root), '-isystem', str(headers), '-fuse-ld=lld'])
    subprocess.run([*cmd,ROOT/(name+'.c'),'-o',exe],check=True)
    return exe

def lines(exe,*args,data=None):
    result=subprocess.run([exe,*map(str,args)],input=data,stdout=subprocess.PIPE,check=True)
    return result.stdout.decode('ascii').splitlines()

def verify(progs,E,R,trace=None):
    W=2**E
    require(R%8==0 and 0<R<=2**51)
    a=lines(progs['kernel_cover'],E,0,R//8)
    b=lines(progs['kernel_audit'],R,data=rules(W))
    require(a[0].startswith(f'# e={E} first=0 end={R//8} bands='))
    require(a[1:-1]==b[:-1],E,'different residual lists')
    survivors=list(map(int,b[:-1]))
    require(survivors==sorted(set(survivors)))
    require(all(0<r<R and r%8==1 for r in survivors))
    slow=int(a[-1].split('extra=')[1].split()[0])
    require(a[-1]==f'# checked={R//8} extra={slow} left={len(survivors)}')
    require(b[-1]==f'# tested={R//8} slow={slow} unresolved={len(survivors)}')
    ns=('\n'.join(map(str,[len(survivors),*survivors]))+'\n').encode('ascii')
    c=lines(progs['kernel_finish'],E,data=ns)
    incomplete,data=audit_residual(W,survivors)
    ks=[v[3] for v in data]
    require([f'open {r}' for r in incomplete]==c[:-1])
    require(c[-1]==f'# e={E} tested={len(survivors)} open={len(incomplete)} '
                  f'direct={len(data)} maxk={max(ks+[0])} sumk={sum(ks)}')
    if E==26:
        require(not incomplete,'the last band must cover every kernel uniformly')
    if trace is not None:
        require(not trace.exists(),'trace exists',trace)
        trace.write_text('n,r,t,k,prefix\n'+''.join(','.join(map(str,t))+'\n' for t in data),
                         encoding='ascii',newline='\n')
    return summary(E,R,slow,survivors,incomplete,data)

def summary(E,R,slow,survivors,incomplete,data):
    ks=[v[3] for v in data]
    return dict(E=E,r_exclusive=R,indices=R//8,uncached=slow,first_residual=len(survivors),
        incomplete=len(incomplete),direct=len(ks),max_k=max(ks+[0]),sum_k=sum(ks),
        first_sha256=digest(survivors),incomplete_sha256=digest(incomplete),
        witness_sha256=digest(','.join(map(str,v)) for v in data))

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--cc',default=os.environ.get('CC','cc'))
    ap.add_argument('--small-crt',action='store_true',
                    help='use freestanding Windows headers with leanc.exe')
    ap.add_argument('--tmp',type=Path)
    ap.add_argument('--trace',type=Path,help='write a new CSV for each tested band')
    ap.add_argument('--band',nargs='+',type=int,choices=range(16,27))
    ap.add_argument('--power',type=int,choices=(37,40),default=40)
    args=ap.parse_args()
    selected=args.band or list(range(16,27))
    if args.trace is not None:
        args.trace.mkdir(parents=True,exist_ok=True)
    target=ROOT/'kernel-verification.json'
    ref=json.loads(target.read_text(encoding='utf8')) if target.exists() else None
    with TemporaryDirectory(dir=args.tmp) as d:
        progs={name:compile_c(d,name,args.cc,args.small_crt) for name in
               ('kernel_cover','kernel_finish','kernel_audit')}
        for e in selected:
            limit=2**(e+5) if e<26 else 2**args.power
            path=None if args.trace is None else args.trace/f'band-{e}.csv'
            start=time.monotonic()
            result=verify(progs,e,limit,path)
            if ref is not None:
                require(result==ref[str(limit)],'reference discrepancy',result)
            print(json.dumps(result,sort_keys=True),flush=True)
            print('Elapsed %.1f s'%(time.monotonic()-start),flush=True)
    print('OK for the selected bands. The initial range uses the separate polygonal-number sieve.')

if __name__=='__main__':
    main()

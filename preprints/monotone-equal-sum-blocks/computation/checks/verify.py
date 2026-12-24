"""Recompute the row witnesses and check every entry with exact integers."""
from pathlib import Path
from collections import Counter
from hashlib import sha256
import subprocess
import sys

def need(pred, obj):
    if not pred:
        raise ValueError(obj)

def parse(line, K):
    k, n, c, m, *d = map(int, line.split()[1:])
    need(k == K and 3 <= n <= 2*k-2 and k <= c <= n*k//2 and
         2 <= m <= (k+1)*((k+1)**2//4)//2 and len(d) == k+1 and min(d) >= 0, line)
    y = [sum(d[j:]) for j in range(k+1)]
    need(sum(y) == m*n and sum(i*z for i,z in enumerate(y)) == m*c, line)
    return [k,n,c,m,*y]

def verify(data, answer):
    k,n,c,m,*y = data
    t,*z = map(int,answer.split())
    need(1 <= t <= m and len(z) == t*(k+1) and min(z) >= 0, (data,answer))
    for j in range(t):
        r = z[j*(k+1):(j+1)*(k+1)]
        need(sum(r) == n and sum(i*x for i,x in enumerate(r)) == c, (data,r))
        y = [a-b for a,b in zip(y,r)]
    need(min(y) >= 0 and all(a >= b for a,b in zip(y,y[1:])), (data,t,y))
    need(sum(y) == (m-t)*n and sum(i*x for i,x in enumerate(y)) == (m-t)*c, (data,t,y))
    return t

def solve(path, rows, cap=5000):
    source = ''.join(' '.join(map(str,r))+'\n' for r in rows)
    raw = subprocess.run([str(path),str(cap)],input=source.encode('ascii'),
                         stdout=subprocess.PIPE,timeout=90,check=True).stdout
    result = raw.decode('ascii').splitlines()
    need(len(rows) == len(result), 'wrong number of answers')
    return result

def check(path, lines, K, budget=5000, step=250):
    cnt = Counter()
    digest = sha256()
    last = None
    failed = []
    buf = []
    levels = Counter()
    def flush():
        if not buf:
            return
        inputs = [parse(a,K) for a in buf]
        for l, data, ans in zip(buf, inputs, solve(path,inputs,budget)):
            method = 'integer search'
            if ans.strip() == "0":
                method = 'memoized search'
                ans = dfs2(data)
            if ans.strip() == "0":
                method = 'rational then integer'
                ans = simplex_round(data)
            levels[method] += 1
            if ans.strip() == "0":
                failed.append(l)
            else:
                cnt[verify(data, ans)] += 1
                digest.update((l.strip()+'\n'+ans.strip()+'\n').encode('ascii'))
        buf.clear()
    Ns = []
    for l in lines:
        if l.startswith('N '):
            last = list(map(int,l.split()[1:]))
            need(len(last)==9 and last[0] == K and last[3] == sum(last[4:8]), l)
            Ns.append(last[1])
        else:
            need(l.startswith('Q '),l)
            buf.append(l)
            if len(buf) == step:
                flush()
    flush()
    need(Ns == list(range(3,2*K-1)) and last[7]==sum(cnt.values())+len(failed), (K,Ns,last))
    return {'K':K, 'visited':last[2], 'terminal':last[3], 'pruned':last[8], 'pending':last[7], 'verified':sum(cnt.values()), 'maxrows':max(cnt,default=0), 'digest':digest.hexdigest(),'methods':dict(levels)},failed
from functools import lru_cache
def gen(K,n,c):
    if c < 0 or c > n*K: return
    if K == 1:
        yield (n-c,c)
        return
    for a in range(max(0,c-(K-1)*n),min(c//K,n)+1):
        for r in gen(K-1,n-a,c-K*a):
            yield r+(a,)
@lru_cache(maxsize=30)
def small(K,n,c):
    return list(gen(K,n,c))

def dfs2(data,cap=1500):
    K,n,c,m,*y=data
    seen=set()
    def sub(t,q,B):
        if t==1:return [q]
        if q in seen:return None
        if len(seen)>=cap:raise TimeoutError
        seen.add(q)
        j=max(i for i,x in enumerate(q)if x)
        S=[]; F=[]
        for r in B:
            if any(x>b for x,b in zip(r,q)):continue
            F.append(r)
            if r[j]:
                z=tuple(b-x for x,b in zip(r,q))
                if all(a>=b for a,b in zip(z,z[1:])):return [r]
                S.append((sum(abs(t*x-b)for x,b in zip(r,q)),r,z))
        for _,r,z in sorted(S):
            v=sub(t-1,z,F)
            if v is not None:return [r]+v
        return None
    try:a=sub(m,tuple(y),small(K,n,c))
    except TimeoutError:return '0'
    if not a:raise ValueError(data)
    return ' '.join([str(len(a))]+[str(x) for r in a for x in r])

from fractions import Fraction
from math import floor

def extreme(y, B):
    """Find a nonnegative rational row combination by phase I, Bland pivots."""
    d = len(y)
    e = [tuple(int(i==j) for j in range(d)) for i in range(d)]
    T = [[Fraction(r[i]) for r in B + e] + [Fraction(y[i])] for i in range(d)]
    N = len(B)
    idx = list(range(N,N+d))
    while True:
        art = [T[i] for i,u in enumerate(idx) if u>=N]
        if not art or not sum(r[-1] for r in art):
            return [(B[u],T[i][-1]) for i,u in enumerate(idx) if u<N and T[i][-1]]
        j = next((j for j in range(N+d) if j not in idx and sum(r[j] for r in art) > int(j>=N)),None)
        if j is None:raise ValueError('no rational decomposition',y)
        _,_,i = min((r[-1]/r[j],idx[i],i) for i,r in enumerate(T) if r[j]>0)
        idx[i] = j
        a = T[i][j]
        T[i] = [x/a for x in T[i]]
        for u,r in enumerate(T):
            if u!=i and r[j]:
                T[u] = [x-r[j]*b for x,b in zip(r,T[i])]

def simplex_round(data):
    K,n,c,m,*y = data
    a = [r for r in small(K,n,c) if all(x<=b for x,b in zip(r,y))]
    for B in (a, a[::-1]):
        e = extreme(y,B)
        w = [r for r,u in e for _ in range(floor(u))]
        z = [x-sum(r[i] for r in w) for i,x in enumerate(y)]
        if all(a>=b for a,b in zip(z,z[1:])) and w:
            return ' '.join([str(len(w))]+[str(x)for r in w for x in r])
        if len(w) == m:raise AssertionError
        try:p=dfs2([K,n,c,m-len(w),*z],3000)
        except ValueError:continue
        if p!='0':
            t,*b=p.split()
            return ' '.join([str(len(w)+int(t))]+[str(x)for r in w for x in r]+b)
    return '0'

def main():
    import argparse
    import json
    import os
    import tempfile

    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--max-k', type=int, default=12)
    ap.add_argument('--min-k', type=int, default=3)
    ap.add_argument('--cc', default=os.getenv('CC','cc'))
    ap.add_argument('--lean-sysroot', type=Path)
    ap.add_argument('--no-reference', action='store_true')
    ap.add_argument('--workdir',type=Path,help='directory for temporary build and enumeration files')
    cfg = ap.parse_args()
    need(3 <= cfg.min_k <= cfg.max_k <= 14, 'expected 3 <= min-k <= max-k <= 14')
    src = Path(__file__).resolve().parent
    expect = {} if cfg.no_reference else json.loads((src/'results.json').read_text(encoding='utf-8'))
    suffix = '.exe' if os.name=='nt' else ''
    with tempfile.TemporaryDirectory(dir=cfg.workdir) as d:
        p = Path(d)
        def compile_c(stem):
            flags = ['-O3','-std=c11','-Wall','-Wextra']
            dst = p/(stem+suffix)
            if cfg.lean_sysroot:
                flags += ['--sysroot='+str(cfg.lean_sysroot),'-fuse-ld=lld','-DLEAN_SYSROOT']
            if os.name=='nt':
                flags += ['-Wl,--stack,16777216']
            subprocess.run([cfg.cc,*flags,str(src/(stem+'.c')),'-o',str(dst)],check=True)
            return dst
        enum = compile_c('mxenum')
        find = compile_c('mxwitness')
        for K in range(cfg.min_k,cfg.max_k+1):
            with tempfile.TemporaryFile(mode='w+',encoding='ascii',dir=p) as f:
                subprocess.run([str(enum),str(K)],stdout=f,check=True)
                f.seek(0)
                result,bad = check(find,f,K)
            need(not bad, ('no witness',len(bad),bad[:1]))
            if not cfg.no_reference:
                need(result==expect[str(K)], ('reference output differs',K,result))
            print(json.dumps(result,sort_keys=True),flush=True)

if __name__ == '__main__':
    main()

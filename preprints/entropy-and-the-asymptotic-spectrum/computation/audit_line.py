"""Finite checks for the line spectrum and its mutual-information interpretation.

Graph selection, type encoders, injectivity, thresholds and integer probability
comparisons use exact arithmetic. The entropy evaluations use floating point
or Decimal. These checks do not invoke or reprove the external spectrum theorem.
"""
from collections import Counter, defaultdict
from decimal import Decimal as D, localcontext
from itertools import product, combinations, combinations_with_replacement, permutations
from math import gcd, log2, comb, fsum, isclose
from pathlib import Path
import json, random, sys

root=Path(__file__).resolve().parent


def stars(edges,good):
    L=sorted(set(x for x,y in edges))
    R=sorted(set(y for x,y in edges))
    if len(L)>len(R):
        return stars({(y,x) for x,y in edges},{(y,x) for x,y in good})
    m,l=len(L),len(R)
    assert len(set(Counter(x for x,y in edges).values()))==1
    assert len(set(Counter(y for x,y in edges).values()))==1
    assert 4*len(good)>=3*len(edges)>0 and good<=edges
    a,k=(m+3)//4,(l+4*m-1)//(4*m)
    nei=defaultdict(set)
    for x,y in good:nei[x].add(y)
    claimed={}
    centers={}
    for i in range(a):
        x=max((x for x in L if x not in centers),key=lambda t:len(nei[t]-claimed.keys()))
        choices=sorted(nei[x]-claimed.keys())
        assert len(choices)>=k
        centers[x]=i
        for j,y in enumerate(choices[:k]):
            assert (x,y) in good and y not in claimed
            claimed[y]=(i,j)
    # Project the source leg onto exactly the selected edges. Reindex both ends.
    picked={(claimed[y],centers[x],claimed[y]) for x,y in good if
            x in centers and y in claimed and centers[x]==claimed[y][0]}
    assert picked=={((i,j),i,(i,j)) for i in range(a) for j in range(k)}
    return a,k


def graph_checks():
    count=surviving=large=0
    for m in range(1,4):
        for l in range(m,7):
            for deg in range(1,l+1):
                if m*deg%l:continue
                for neigh in product(list(combinations(range(l),deg)),repeat=m):
                    if any(sum(y in s for s in neigh)*l!=m*deg for y in range(l)):continue
                    edges={(i,j) for i,x in enumerate(neigh) for j in x}
                    count+=1
                    for loss in range(len(edges)//4+1):
                        for rem in combinations(sorted(edges),loss):
                            stars(edges,edges-set(rem))
                            surviving+=1
    rng=random.Random(20261216)
    for m,l in [(3,96),(8,64),(9,90),(12,24),(16,96),(17,85),(20,20),(24,144),(32,64)]:
        g=gcd(m,l)
        for h in sorted({1,g,max(1,g//2)}):
            edges={(i,j) for i in range(m) for j in range(l) if (i-j)%g<h}
            for trial in range(7):
                order=sorted(edges)
                if trial:rng.shuffle(order)
                stars(edges,set(order[len(edges)//4:]))
                large+=1
    return dict(regular_graphs=count,deletions_including_empty=surviving,larger_graphs=large)


def type_checks():
    """Every row of the joint type has one deterministic four-label record."""
    rng=random.Random(20261217)
    words=tests=collisions=long_wires=0
    random_failures=0
    for n in range(3,8):
        for trial in range(8):
            # tuple=(near left, far left, near right, far right)
            base=tuple(rng.sample(list(product(range(2),repeat=4)),n))
            rows=sorted(set(permutations(base)))
            edges={(tuple(zip(*r))[0:2],tuple(zip(*r))[2:4]) for r in rows}
            assert len(edges)==len(rows)
            records=list(zip(*sorted(edges)))
            enc=[]
            for record in records:
                Dct=defaultdict(set)
                for near,far in record:Dct[far].add(near)
                counts=set(map(len,Dct.values()))
                assert len(counts)==1
                k,=counts
                assert len(set(record))==len(Dct)*k
                h={near:rng.randrange(16*k) for near in sorted(set(t for t,_ in record))}
                loss=lambda H:sum(1 for far in Dct for a in Dct[far] for b in Dct[far]
                    if a!=b and a in H and b in H and H[a]==H[b])
                if 16*loss(h)>len(set(record)):
                    random_failures+=1
                    # Greedy conditional expectation. A single random hash need not work.
                    partial={}
                    far_of=defaultdict(set)
                    for near,far in set(record):far_of[near].add(far)
                    for near in sorted(h):
                        cost=Counter()
                        for far in sorted(far_of[near]):
                            for other in Dct[far]:
                                if other in partial:cost[partial[other]]+=1
                        partial[near]=min(range(16*k),key=lambda i:cost[i])
                    h=partial
                assert 16*loss(h)<=len(set(record))
                det=defaultdict(set)
                for near,far in record:det[far,h[near]].add(near)
                enc.append((h,det))
            def dec(rec,i):
                near,far=rec
                h,det=enc[i]
                cells=det[far,h[near]]
                return (next(iter(cells)),far) if len(cells)==1 else None
            good=set()
            for x,y in edges:
                left,right=dec(x,0),dec(y,1)
                if left is None or right is None:continue
                assert (left,right)==(x,y)
                good.add((x,y))
            collisions+=len(edges)-len(good)
            a,k=stars(edges,good)
            long_wires+=a*k
            tests+=1
            words+=len(edges)
    return dict(types=tests,words=words,greedy_replacements=random_failures,rows_with_ambiguity=collisions,
                rows_in_verified_star_products=long_wires)


def sensitive_distribution():
    """Implicit Gibbs equations for the 2-by-2 example. No series in the iteration."""
    with localcontext() as ctx:
        ctx.prec=82
        P=[D(v)/12 for v in (5,3,1,3)]
        def marg(q):
            return [q[0]+q[1],q[2]+q[3]],[q[0]+q[2],q[1]+q[3]]
        def log(v):return v.ln()/D(2).ln()
        def run(s):
            q=P[:]
            for rep in range(500):
                X,Y=marg(q)
                t=[P[j]*(X[j//2]*Y[j%2])**(-s) for j in range(4)]
                old,q=q,[w/sum(t) for w in t]
                if max(abs(a-b) for a,b in zip(old,q))<D('1e-74'):break
            else:raise ValueError("Gibbs iteration did not converge")
            X,Y=marg(q)
            J=[-log(X[j//2]*Y[j%2]) for j in range(4)]
            mu=sum(q[j]*J[j] for j in range(4))
            psi=s*mu-sum(q[i]*log(q[i]/P[i]) for i in range(4))
            assert all(abs(log(q[i]/P[i])-s*J[i]+psi)<D('1e-70') for i in range(4))
            def residual(blocks):
                return sum(q[i]*q[j]*(J[i]-J[j])**2/(q[i]+q[j]) for i,j in blocks)
            return psi,mu,residual([(0,1),(2,3)]),residual([(0,2),(1,3)])
        a=run(D(0))
        assert abs(a[2])<D('1e-70') and abs(a[3]-D(7)/36)<D('1e-70')
        h=D('1e-15')
        n=run(-h)
        p=run(h)
        second=(p[0]+n[0]-2*a[0])/(h*h)
        assert abs(second-D(2).ln()*2/9)<D('1e-27')
        coeff=(p[2]+n[2])/(2*h*h)
        assert abs(coeff-D(7)/288)<D('1e-27')
        examples=[]
        for x in ('-0.025','-0.005','-0.001','0.001','0.005','0.025'):
            s=D(x)
            psi,rate,vx,vy=run(s)
            examples.append(dict(s=x,rate=f'{rate:.13f}',v_x_over_s_squared=f'{vx/s**2:.13f}',v_y=f'{vy:.13f}'))
        return dict(decimal_digits=ctx.prec,step=str(h),symmetric_coefficient=f'{coeff:.28f}',
                    expected='7/288',variance='2/9',nearby=examples)


def lsum(logs):
    x=max(logs)
    return x+log2(fsum(2.**(v-x) for v in logs))


def collinear(rows):
    """Rows are (#x, cumulative #y) with nondecreasing positive neighbour count.
    G+ from the column sizes, G- from the upper concave hull. a=1, b=2.
    """
    total=sum(x for x,_ in rows)
    cols=0
    groups=[]
    plus_logs=[]
    for m,c in rows:
        assert c>=cols and m>0 and c>0
        dn=c-cols
        cols=c
        if dn:plus_logs.append(log2(dn)+log2(total)/2)
        total-=m
        groups.append((m,dn))
        while len(groups)>=2:
            x,y=groups[-1]
            a,b=groups[-2]
            if a*y>x*b:break
            groups[-2:]=[(a+x,b+y)]
    assert total==0 and all(m*n>0 for m,n in groups)
    gp=2*lsum(plus_logs)
    gm=3*lsum([(log2(m)+2*log2(n))/3 for m,n in groups])
    assert gm>=gp-1e-9
    return gp,gm,groups


def verify_hull(rows,gp,gm,groups):
    """Construct a coupling with uniform marginals in each block.
    Tests the first-order optimality inequalities on *all* allowed edges.
    """
    xx=[]
    yy=[]
    for m,n in groups:
        block=(m*n*n)**(1/3)/2.**(gm/3)
        xx.extend([block/m]*m)
        yy.extend([block/n]*n)
    assert abs(sum(xx)-1)<1e-11 and abs(sum(yy)-1)<1e-11
    at=0
    for m,c in rows:
        for _ in range(m):
            assert sum(xx[:at+1])<=sum(yy[:c])+1e-11
            for j in range(c):assert -log2(xx[at])-2*log2(yy[j])<=gm+1e-10
            at+=1
    entropy=lambda a: -fsum(x*log2(x) for x in a)
    assert abs(entropy(xx)+2*entropy(yy)-gm)<1e-10
    ycounts=[sum(m for m,c in rows if c>=j+1) for j in range(len(yy))]
    assert abs(2*log2(sum(v**.5 for v in ycounts))-gp)<1e-10


def small_minima():
    out=[]
    for n in (1,2,3):
        size=2**n
        w=sorted([2**(n-i.bit_count()) for i in range(size)],reverse=True)
        pre=[sum(w[:i]) for i in range(size+1)]
        total=9**n
        feasible=checked=0
        plus=minus=float("inf")
        for widths in combinations_with_replacement(range(size+1),size):
            if not widths[-1]:continue
            mass=sum(pre[v]*p for v,p in zip(widths,w[::-1]))
            rows=[(1,v) for v in widths if v]
            gp,gm,groups=collinear(rows)
            verify_hull(rows,gp,gm,groups)
            checked+=1
            if 2*mass<total:continue
            feasible+=1
            plus=min(plus,gp)
            minus=min(minus,gm)
        assert checked==comb(2*size,size)-1
        out.append(dict(n=n,nonempty_shapes=checked,feasible=feasible,
                    optimum_plus=round(plus,10),optimum_minus=round(minus,10)))
    return out


def binomial_terms(n):
    a=[1]
    for k in range(n):a.append(a[-1]*(n-k)//(k+1))
    assert sum(a)==1<<n
    return a


def threshold_case(n):
    # [z^j] ((2+z)(2+z^2))^n by logarithmic differentiation.
    a=[4**n]
    denom=9**n
    mass=a[0]
    t=0
    while 2*mass<denom:
        t+=1
        v=sum(((n+1)*j-t)*c*a[t-j] for j,c in enumerate((4,2,2,1)) if 0<j<=t)
        q,r=divmod(v,4*t)
        assert not r and q>0
        a.append(q)
        mass+=q
    assert 2*(mass-a[-1])<denom<=2*mass
    b=binomial_terms(n)
    pref=[]
    v=0
    for x in b:
        v+=x
        pref.append(v)
    rows=[(b[i],pref[min(n,(t-i)//2)]) for i in reversed(range(min(n,t)+1))]
    gp,gm,groups=collinear(rows)
    if n<=64:
        assert sum(x for i,x in enumerate(a))==sum(b[i]*b[j]*2**(2*n-i-j)
                 for i in range(n+1) for j in range(n+1) if i+2*j<=t)
    # Check prefix domination for the two uniform marginals on each part.
    starts=0
    height=0
    for x,y in groups:
        s=0
        while s<x:
            m,c=rows[starts]
            starts+=1
            s+=m
            assert s*y<=(c-height)*x
        assert s==x and c-height==y
        height=c
    assert starts==len(rows)
    rate=3*log2(3)-2
    return dict(n=n,threshold=t,mass=round(mass/denom,9),blocks=len(groups),
                plus_minus_nR=round(gp-n*rate,9),minus_minus_nR=round(gm-n*rate,9),
                gap=round(gm-gp,9),gap_minus_half_log=round(gm-gp-log2(n)/2,9))


def info_tests():
    rng=random.Random(20261218)
    n=0
    for m in range(3,26):
        for j in range(20):
            rows=Counter((rng.randrange(4),rng.randrange(4),rng.randrange(3)) for i in range(m))
            shapes=[(0,1,2),(0,2),(1,2),(2,)]
            def observe(cell,subset):return tuple(cell[j] for j in subset)
            marginal={}
            for S in shapes:
                marginal[S]=Counter()
                for x,v in rows.items():marginal[S][observe(x,S)]+=v
            def obs(x,S):return marginal[S][observe(x,S)]
            def H(S):return sum(c/m*log2(m/c) for c in marginal[S].values())
            xyz,xz,yz,z=shapes
            a,b,c=sorted(rng.sample(range(1,10),3))
            plus=a*H(xyz)+(b-a)*H(yz)+(2*c-b)*H(z)
            minus=a*H(xz)+b*H(yz)+(2*c-b-a)*H(z)
            mi=0.
            for x,v in rows.items():
                l=[log2(m/obs(x,S)) for S in shapes]
                f=a*l[0]+(b-a)*l[2]+(2*c-b)*l[3]
                g=a*l[1]+b*l[2]+(2*c-b-a)*l[3]
                delta=log2(v*obs(x,z)/(obs(x,xz)*obs(x,yz)))
                assert abs(g-f-a*delta)<1e-12
                mi+=v*delta/m
            assert mi>-1e-13 and abs(minus-plus-a*mi)<1e-12
            n+=1
    return n


def main():
    if not __debug__:raise ValueError("assertions must be enabled")
    data=dict(graph=graph_checks(),types=type_checks(),sensitivity=sensitive_distribution(),
              conditional_information_checks=info_tests(),minimal_shapes=small_minima(),
              threshold_sets=[threshold_case(n) for n in (1,2,3,4,8,16,32,64,128,256,512,1024,2048,4096,8192)])
    dest=root/'data'/'line.json'
    if '--write' in sys.argv:
        dest.write_text(json.dumps(data,indent=2)+'\n',encoding='utf8',newline='\n')
    else:assert data==json.loads(dest.read_bytes())
    print('OK',data['graph'],data['types'],data['sensitivity']['symmetric_coefficient'])
    print(data['minimal_shapes'])
    for r in data['threshold_sets']:
        print(r['n'],r['threshold'],r['gap'],r['gap_minus_half_log'])


if __name__=='__main__':main()

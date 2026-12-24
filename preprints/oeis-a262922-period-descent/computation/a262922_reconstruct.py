"""Exact two-dimensional candidate reconstruction for A262922 R1.H2.

Standard-library only.  Each output is a finite calculation. 'linear' tests
only degree one. A passing line is necessary in the larger box, but has no
bearing on the existence of higher-degree polynomials outside it.
"""
import argparse
import csv
import math
from collections import Counter
from pathlib import Path

CAP=(593,566,496,582,486,514)

def ordinate(R,n):
    x=1
    for j in range(1,n+1):
        yield j,x
        g=math.gcd(j,x)
        x=x+j+R if g==1 else x//g

def trace(R,b):
    y,P,U=-b,1,0
    for j in range(R,0,-1):
        g=math.gcd(j,abs(y))
        if g>1:y//=g;P*=g
        else:y+=R-j;U+=P
    return P*abs(y),U

def actual_mass(R,v):
    mask=(1<<v)-1
    S,P,x,j=0,1,1,0
    while P:
        j+=1
        g=math.gcd(j,x)
        if g==1:
            x+=j+R; S=(S+P)&mask
        else:
            x//=g; P=P*g&mask
    return j,S

def norm(u):return u[0]*u[0]+u[1]*u[1]

def gauss(S,q):
    # Lattice c*(-S)+a=0 mod q.
    u=(1,(S+q//2)%q-q//2)
    v=(0,q)
    while True:
        if norm(u)>norm(v):u,v=v,u
        nu=norm(u)
        d=u[0]*v[0]+u[1]*v[1]
        if 2*abs(d)<=nu:break
        t=(2*d+nu)//(2*nu)
        v=(v[0]-t*u[0],v[1]-t*u[1])
    assert abs(u[0]*v[1]-u[1]*v[0])==q
    return u,v

def box(S,t):
    B=1<<(2*t+2)
    q=16*B*B
    u,v=gauss(S,q)
    assert norm(u)<=norm(v) and 3*norm(u)**2<=4*q*q
    lines=[]
    for i in range(-3,4):
        for j in range(-3,4):
            c,a=i*u[0]+j*v[0], i*u[1]+j*v[1]
            if 0<c<5*B and 2*abs(a)<7*B and c+abs(a)<7*B:
                assert (a-c*S)%q==0
                lines.append((c+abs(a),c,a))
    assert lines
    w,c,a=min(lines)
    # A vector of 1-norm < B, if it exists, must be a multiple
    # of u. The determinant is 16*B^2 and the Euclidean norm of u
    # would be <B. Our enumeration contains u or -u in this case.
    assert (w<B)==(abs(u[0])+abs(u[1])<B)
    return c,a,w<B

def decide(R,t,S,traces,v):
    B=1<<(2*t+2)
    c,a,short=box(S,t)
    k=math.gcd(c,a)
    A,d=abs(a)//k,c//k
    status='undecided'
    left=[]
    if a>=0:status='sign'
    elif not(B<=d<4*B):status='denominator'
    elif d%2==0:status='even'
    elif not((R-7)*A<d<(R-1)*A):status='real'
    elif not((100*R-CAP[R%6])*A<100*d):status='cap'
    else:
        for b,(P,U) in enumerate(traces,1):
            rem=P*A-U*d
            if 0<rem<=6*d and b*d<6*rem+6*d:left.append(b)
        if not left:status='left'
        elif (A+d*S) % (16*B*B):status='primitive'
        elif (A+d*S) % (1<<min(v,(1<<(2*t))//(25*t))):status='precision'
    return dict(R=R,t=t,linear=int(short),c=c,a=a,A=A,d=d,k=k,
                seeds=' '.join(map(str,left)),reason=status)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('R',type=int,nargs='+')
    p.add_argument('--first',type=int,default=10)
    p.add_argument('--last',type=int,default=200)
    p.add_argument('--extra',type=int,default=64)
    p.add_argument('--csv',type=Path)
    a=p.parse_args()
    assert a.first>=10 and a.last>=a.first and a.extra>=0 and min(a.R)>=17
    fp=a.csv.open('w',encoding='utf-8',newline='') if a.csv else None
    writer=None
    try:
        for R in a.R:
            start=max(a.first,(R+1)//2)
            if a.last<start:continue
            v=4*a.last+8+a.extra
            n,S=actual_mass(R,v)
            if n>2*(1<<(2*start))+1:
                raise ValueError('common prefix is too long. Split the chosen scales.')
            data=[trace(R,b) for b in range(1,42)]
            stats=Counter();lines=[]
            for t in range(start,a.last+1):
                result=decide(R,t,S,data,v)
                stats[result['reason']]+=1
                if result['linear']:lines.append(t)
                if fp:
                    if not writer:
                        writer=csv.DictWriter(fp,fieldnames=result.keys())
                        writer.writeheader()
                    writer.writerow(result)
            print('R',R,'t',start,'to',a.last,'prefix',n,'bits',v,
                  'short lines',len(lines),lines[:8],dict(stats),flush=True)
    finally:
        if fp:fp.close()

if __name__=='__main__':main()

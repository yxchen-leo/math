"""Independent checks for the small-modulus curvature estimate. Python >=3.10."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
from itertools import combinations_with_replacement
import json,sys
from audit_graph import log_interval

S,T,L=2**40,2**28,2**20
root=Path(__file__).resolve().parent


def div(z,d):
    return abs(z)//d*(-1 if z<0 else 1)


def verify_constants():
    def exp_bounds(z):
        term=total=Q(1)
        for j in range(1,61):
            term*=z/j
            total+=term
        assert 0<=z<61
        return total,total+term*z/(61-z)
    def em(z):return 1/exp_bounds(z)[0]
    for x,v in [(Q(7,2),Q(33,100)),(Q(4),Q(23,100))]:
        assert 8*x*x*em(x)**2<v*v*(1-3*em(x))**2
    for x,v in [(Q(7,2),Q(413,1000)),(Q(9,2),Q(165,1000))]:
        a,b=x*Q(138,100),x*Q(361,100)
        D=2*(em(a/2)+em(b/2))
        assert D<1 and 4*x*x*exp_bounds(x/16)[1]**2*(em(a)+em(b))*(a*a*em(a)+b*b*em(b))<(v*(1-D))**2
    for y in [Q(138,100),Q(361,100)]:
        assert ((5-2*y)**2>5 if 2*y<5 else (2*y-5)**2<5)
    assert Q(124,400)<(Q(19,20)-Q(4,19))**2
    assert Q(7,128)<Q(3*47,2500) and Q(21,47)<(Q(47,50)-Q(12,47))**2
    assert Q(49,100)-Q(9,128)>Q(413,1000)
    assert Q(49,100)-Q(4,64)>Q(33,100)
    # Fourth-derivative coefficients, interpolation and arithmetic sizes.
    assert Q(480)*em(Q(2))<81 and Q(6)<Q(49,20)**2
    assert 9+10*Q(49,20)+6+6<46
    assert 81*63**3/Q(19,400)<(207000-46*63**2-126/Q(19,400))**2
    assert Q(20,19)**2*(Q(1,32)+Q(207000,8*400**2))<Q(22,100)
    assert 726817<L*log_interval(2)[0]<=L*log_interval(2)[1]<726818
    A=B=C=Q(0)
    for _ in range(63):A,B,C=A+1,B+1+A/2,C+1+B
    assert A<=64 and B<=1100 and C<=9*4096
    assert S//20**4-64>6000000 and Q(64*L,6000000)+512+18+3<550
    assert max(160000*29*S,25*T*T,24*T*14*L,32*5*(1<<48))<2**63
    return [str(A),str(B),str(C)]


def node(d,j,weights):
    # Use exact rational distributions and an independent copy of the fixed-point update.
    q=Q(400-j,400)
    p=1-q
    u=p*q
    v=p*160000
    w=u*160000
    assert v.denominator==w.denominator==1
    v=int(v)
    w=int(w)
    X=[(S,0,0)]+[(0,0,0)]*(d-1)
    Y=[(Q(1),Q(0),Q(0))]+[(Q(0),)*3]*(d-1)
    for step in weights:
        W=[]
        Z=[]
        for r in range(d):
            a,b,c=X[r]
            y,z,t=X[r-step]
            W.append((div(160000*a+v*(y-a),160000),
                   div(160000*b+v*(z-b)+w*(y-a),160000),
                   div(160000*c+v*(t-c)+2*w*(z-b),160000)))
            a,b,c=Y[r]
            y,z,t=Y[r-step]
            Z.append((q*a+p*y,q*b+p*z+y-a,q*c+p*t+2*(z-b)))
        X,Y=W,Z
    assert sum(a for a,b,c in Y)==1 and sum(c for a,b,c in Y)==0
    bound=0
    for (a,b,c),(f,g,h) in zip(X,Y):
        assert abs(a-S*f)<=64 and abs(b-S*u*g)<=1100 and abs(c-S*u*u*h)<=9*4096
        if not a:
            assert f==g==h==0
            continue
        t=a.bit_length()-1
        j0=(a>>(t-11))-2048
        ell=(40-t)*726817-sum((1<<30)//i for i in range(2048,2048+j0))//1024
        c0=div(c,4096)
        b0=max(0,abs(b)-1100)//4096
        a0=(a+64+4095)//4096
        z=div(c0*(ell+(-550 if c0<0 else 550)),L)+131-b0*b0//a0
        low,high=log_interval(f)
        assert -L*low<=ell+550 and -L*high>=ell-550
        assert z>=T*u**2*(max(-h*low,-h*high)-g*g/f)
        bound+=z
    assert 32*bound<T
    return bound


def main():
    dest=root/'data'/'audit_residue.json'
    inp=[v for v in sys.argv[1:] if v!='--write']
    if inp:
        lines=Path(inp[0]).read_text(encoding='utf8').splitlines()
    else:
        lines=json.loads(dest.read_bytes())['lines']
    assert len(lines)==3
    total=checks=0
    for k,line in enumerate(lines):
        token=line.split()
        assert token[0]=='OK'
        d,lo,hi,count,num,dd,j,*V=map(int,token[1:])
        assert d==dd==k+3 and lo==20 and hi==200 and len(V)==d-1
        assert count==181*(comb(63+d-1,d-1)-1)
        assert node(d,j,[i for i,c in enumerate(V,1) for _ in range(c)])==num
        total+=count
        for n in range(1,5):
            for w in combinations_with_replacement(range(1,d),n):
                for j in [20,79,139,200]:
                    node(d,j,w)
                    checks+=1
    assert total==147391377
    data={'lines':lines,'total':total,'error_bounds':verify_constants(),'sample_nodes':checks}
    if '--write' in sys.argv:
        dest.write_text(json.dumps(data,indent=2)+'\n',encoding='utf8',newline='\n')
    else:
        assert data==json.loads(dest.read_bytes())
    print('OK',total,checks, data['error_bounds'])


if __name__=='__main__':main()

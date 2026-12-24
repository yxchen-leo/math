"""Independent integer interval bound: v=h+z(s-h), 0<=z<=1.

The mesh in z is independent of the mesh in t,s. All endpoints for
levels are integral in the units chosen below. No C library is needed.
"""
import argparse
from fractions import Fraction as F

SCALE = 10**10


def log_upper(x, y):
    # The tail from power 25 is bounded by an ordinary geometric series.
    # Keep all rational operations exact with Python's integers.
    assert x >= y > 0
    n, d = x-y, x+y
    p, q = n, d
    acc = 0
    for j in range(1, 25, 2):
        acc -= (-2*SCALE*p)//(j*q)
        p, q = p*n*n, q*d*d
    return acc-(-2*SCALE*p*d*d)//(25*q*(d*d-n*n))


def compute(grid=3000, vertical=90):
    assert grid % 600 == 0 and grid > 0 and vertical > 0
    step = 4*vertical*2*3*7*19
    den = grid*step
    cap, c = 3*den//5, 2*den//15
    boundary = 5*den//8
    total = [0, 0]
    def tent(x):
        return min((den+x)//2,den-3*x//2)
    cells = 0
    for t0 in range(23*den//200,den//5,step):
        t1=t0+step
        for s0 in range(17*den//200,t0,step):
            s1 = s0+step
            if t1+3*s1>cap or t0+5*s0<boundary:
                continue
            cells += 1
            x0,x1=t0+s0,t1+s1
            big=s0>=c
            if big:
                dlo=dhi=cap
                old0=max(den-3*s1,t0+3*s0)
                old1=max(den-3*s0,t1+3*s1)
                w1=max(den-t0-5*s0,s1)
                d0=max(den-t1-4*s1,2*s0)
            else:
                assert s1<=c
                dlo=max(cap,min(tent(x0),tent(x1)))
                dhi=max(cap,tent(x0),tent(x1),boundary if 4*x0<=den<=4*x1 else 0)
                old0=old1=cap
                w1=cap-t0-2*s0
                d0=cap-x1
            # Jensen bound on log(1+delta/w) divided by delta.
            log=log_upper(w1,s0)
            b=2*w1+dhi-old0
            y=2*(dlo-old1)*den*max(0,2*SCALE*d0-log*b)//((dhi-x0)*b*d0)
            # For fixed z, v decreases in t, and the sign of its
            # derivative with respect to s changes once at z=1/5.
            # t+s+v and s-h are increasing in both t and s.
            v00=(boundary-x0)//4
            v11=(boundary-x1)//4
            v10=v01=(boundary-t1-s0)//4
            w00=(s0-v00)//vertical
            w11=(s1-v11)//vertical
            w10=(s0-v10)//vertical
            w01=(s1-v01)//vertical
            assert 0<=w00<=w11
            add=0
            for j in range(vertical):
                u=min(v10,v11)
                U=max(v00+w00,v01+w01)
                # c_i are the three permissible prefix allocations.
                c1=min((den+t0+u)//2,den-3*(t1+U)//2,den-2*s1)
                c2=min((den+s0+u)//2,den-3*(s1+U)//2,den-2*t1)
                c3=min(den-2*s1,den-s1-2*U,(2*den-2*t1+s0+u)//3,(8*den+3*t0)//14)
                e=max(c1,c2,c3,x0+39*u//19)
                # At small s the original level is always available.
                diff=e-dhi
                if diff>0 or (big and diff<0):
                    if diff>0:
                        z,v,w=x0+v00,U,w00
                    else:
                        z,v,w=x1+v11+w11,u,w11
                    assert dhi>z and e>z and v>0
                    add+=2*diff*SCALE*den*w//((dhi-z)*(e-z)*v)
                v00+=w00
                v01+=w01
                v10+=w10
                v11+=w11
            assert v00==v10==s0 and v01==v11==s1
            total[big]+=max(0,y+add)*den*den//(t1*s1)
    value=F(sum(total),SCALE*grid*grid)
    print('Python:',grid,vertical,cells,total,value,format(float(value),'.12f'),flush=True)
    return value


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--grid',type=int,default=3000)
    ap.add_argument('--vertical',type=int,default=90)
    args=ap.parse_args()
    answer=compute(args.grid,args.vertical)
    assert answer>F(43,1000)

"""Bound two angular remainders by marking the smaller primes.
All the tests are comparisons of rationals.
"""
from MidpointMass import Q,fac,cs,bigtail,signed_magnitude,masses,initial,P
def kbound(r,k,m):
    assert 2<=m<=r and 2*m<k
    v=Q(fac(k-m),fac(k)*fac(m))
    u=Q(m,k)
    c=max(Q(4),2*(1-u)**(r-m)/(Q(1,2)-u))
    d=Q(2*k,3)
    J=d*m/(m-1) if c<=d else c+d*(d/c)**(m-1)/(m-1)
    return Q(2**(k-2)*fac(r),(k-m)**(r-m))*v*J

def kb(r,k):
    return min(kbound(r,k,m) for m in range(2,min(r,(k-1)//2)+1))

def joint(r,end):
    a,c=Q(0),Q(0)
    for k in range(r+3,end,2):
        y=kb(r,k)
        mass=signed_magnitude(r,k)[1] if k==r+3 else cs(r,k)
        score=mass*(2*a+y)
        a+=y
        c+=score
        if k<r+9:
            print('k, K(k), mass, accumulated',k,float(y),float(mass),float(c))
    assert 2*r<end and Q(2*end,3) >= 2/(Q(1,2)-Q(r,end))
    u=kbound(r,end,r)
    assert Q(2*end,3)>=4
    q=4/(P*r)
    assert 2*q<1
    # kbound(r,k,r) grows at most by a factor of 4 every two indices.
    # Thus 2*prefix+current <= (2*a+5*u/3)*4^j.
    tail=(2*a+Q(5,3)*u)*(5**r/P*q**end/(1-4*q*q)+r/P*2**end/(fac(end)*(end-r))/(1-Q(16,(end+1)*(end+2))))
    print('tail',float(tail),'joint',float(c+tail))
    return c+tail

def check():
    initial()
    for r,K,j,y0,y1,e,target,ratio,tolerance in [
            (4,25,'.030539','49.13014','49.13015','.05365','49.0273','.99791','.15651'),
            (5,24,'.003057','81.03782','81.03783','.007851','81.0337','.99995','.01199')]:
        jj=joint(r,K)
        err,d,dl,_,_,_=masses(r,K)
        upper=(2*r-1+d)**2
        lower=(2*r-1+dl)**2
        loss=2*d-dl**2+2*err+jj
        required=upper+loss-Q(tolerance)
        print('r, prediction, loss, sufficient lower',r,float(upper),float(loss),float(required))
        assert Q(y0)<lower<=upper<Q(y1)
        assert jj<Q(j) and loss < Q(e)
        assert Q(y1)+Q(e)-Q(tolerance)<Q(target)
        assert required<Q(target)<Q(ratio)*lower
    print('Joint comparisons passed.')

if __name__=='__main__':
    check()

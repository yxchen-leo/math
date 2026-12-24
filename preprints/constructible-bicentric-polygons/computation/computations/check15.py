"""Independent exact checks for the 15-gon. Run from the directory containing check66.py."""
from check66 import sqrt

class Poly:
    """A bivariate polynomial over Z, indexed by the powers of r and t."""
    def __init__(self, terms):
        self.terms = {k: a for k, a in terms.items() if a}

    def __add__(self, other):
        ans = self.terms.copy()
        for k, a in poly(other).terms.items():
            ans[k] = ans.get(k, 0) + a
        return Poly(ans)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k:-a for k,a in self.terms.items()})

    def __sub__(self, other):
        return self + (-poly(other))

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        ans = {}
        for (i,j), a in self.terms.items():
            for (k,l), b in poly(other).terms.items():
                key = i+k, j+l
                ans[key] = ans.get(key, 0) + a*b
        return Poly(ans)

    __rmul__ = __mul__

    def __pow__(self,n):
        assert n >= 0
        c = poly(1)
        for _ in range(n):
            c *= self
        return c

def poly(x):
    return x if isinstance(x,Poly) else Poly({(0,0):x})

def quotient(P,D):
    lead = max(D.terms)
    v = D.terms[lead]
    assert abs(v)==1
    R = P
    Q = poly(0)
    while R.terms:
        i,j = max(R.terms)
        assert i >= lead[0] and j >= lead[1]
        L = Poly({(i-lead[0],j-lead[1]):R.terms[i,j]//v})
        R -= D*L
        Q += L
    assert not (P-D*Q).terms
    return Q

def algebra():
    r,t = Poly({(1,0):1}),Poly({(0,1):1})
    B = r**2+r-1
    K = (r**2+1)*(r**4-2*r**3-6*r**2+2*r+1)
    G = B**2*t**8-6*r**3*B*t**4-r**2*K*t**2-3*r**6
    assert not (K-((r-1)**4*(r+1)**2-4*r**4-4*r*B)).terms
    assert not (K**2-64*B*r**5-(r**2-1)**5*(r**2-4*r-1)).terms
    assert not ((r-1)**2*(r+1)**4*r**2 -
                (4*r**4 + K*r**2 + 4*B*r**5)).terms
    U,V,W = r*(r-1)*(r+1)**2*t, r*(r-1)**2*(r+1)*t, B*t**4-r**3
    J,H = 2*r*(B*t**2-r),2*(B*t**2-r**3)
    n = [0,U-W,W-V,1,U+W,t,r,W+V,-W-V]
    d = [1,J,H,1,J,1,1,H,H]
    for i in range(2,8):
        A = n[i-1]*n[i+1]*(r**3*J**2*d[i]**2-B*n[1]**2*n[i]**2)
        C = d[i-1]*d[i+1]*r**3*(n[i]**2*J**2-n[1]**2*d[i]**2)
        Q = quotient(A-C,G)
        print("adjacent triple",i, "quotient terms", len(Q.terms), "remainder zero")

def interval():
    w = 13-sqrt(61)
    r = (w+sqrt(w*w+4))/2
    b = (w+1)/r**2
    u = r*(1-b)/2
    a = u*u-1-b
    z = 4*b+w*w*(w+1)/(3*r*r)
    y = (sqrt(z)+sqrt(12*b-z+8*a*b/sqrt(z)))/2
    t = sqrt(y/b)
    d = (b*t**4-1)/2
    e = r*(b*r*r-1-u)
    s = (t*e-r*d)/(b*r*r*t*t-1)
    v = (d-t*u)/(b*t*t-1)
    h = (r*d+t*e)/(b*r*r*t*t-1)
    j = (t*u+d)/(b*t*t-1)
    L = (t*t+r*r-(1+b*t*t*r*r)*s*s)/(2*t*r)
    k = sqrt((a-sqrt(a*a-4*b))/2)
    bounds = [(w,5,6),(b,'.21','.22'),(a,3,4),(z,2,3),(s,'.25','.26'),
              (v,'.56','.57'),(h,'1.66','1.67'),(t,'2.83','2.84'),
              (r,'5.37','5.38'),(j,'17.23','17.24'),(L,'1.10','1.11'),
              (k,'.25','.27')]
    for x,lo,hi in bounds:
        assert x.inside(lo,hi)
    assert (b*t*t).l>1 and (b*r*r*t*t).l>1
    assert (k*j).l>1
    print("All strict intervals verified, including all denominators and the reversed end chord.")

if __name__=="__main__":
    algebra()
    interval()

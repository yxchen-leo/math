from sympy import *
x,y=symbols('x y',real=True)
X=x*Rational(3,2);Y=y*Rational(3,2)
z=x+I*y
r=x*x+y*y
curve=x**3-3*x*y*y-Rational(3,2)*(x**4-y**4)
# critical P-iQ
cm=expand(-(z*conjugate(z)-z*z+Rational(3,2)*(z*conjugate(z)**2-z**2*conjugate(z))-Rational(9,4)*z**2*(z**2+conjugate(z)**2))/4)
p,q=cm.as_real_imag()
q=-q
def coeff(d,high=3):
    terms=[]
    for n in range(0,d+1):
        for j in range(0,n+1,2):
            w=X**(n-j)*Y**j
            terms.append((('F',n-j,j),((n+2)*w,(y*y-x*x+n*(x*x-x-y*y))*w,(2*x*y+n*(1-2*x)*y)*w,S.Zero)))
    for n in range(3,d+high+1):
        for j in range(0,n+1):
            if n==3 and j%2==0: continue
            w=X**(n-j)*Y**j
            if j%2==0:
                terms.append((('G',n-j,j),(S.Zero,diff(w,x),-diff(w,y),w*(1-x)*(3-n))))
            else:
                terms.append((('H',n-j,j),(S.Zero,diff(w,y),diff(w,x),w*y*(3-n))))
    return terms
def matrix(terms,double):
    M=[]
    c=Poly(curve,x,y,domain=QQ)
    r2=c*c
    for nm,(A,B,C,D) in terms:
        rows={}
        for i,f in enumerate([B+2*A*p,C+2*A*q,D+p*B+q*C+A*(p*p+q*q)]):
            for ij,val in Poly(expand(f),x,y,domain=QQ).rem(r2 if i==2 and double else c).terms():
                if val:rows[i,*ij]=val
        M.append(rows)
    ks=sorted(set.union(*(set(t)for t in M)))
    return Matrix([[t.get(k,0)for t in M]for k in ks])

# Exact tests. No cache, floating point arithmetic, or optimisation solvers.
terms = coeff(4)
M = matrix(terms, True)
assert terms[0][0]==('F',0,0)
r=Rational(2,3)
row=Matrix([[entry[0].subs({x:r,y:0})+Rational(52,27)*int(i==0)
             for i,(_,entry) in enumerate(terms)]])
print("p0 =",p,"q0 =",q)
assert expand(4*cm*conjugate(z)**2 - z**2*conjugate(z)**2-z**4).as_poly(x,y,domain=QQ_I).rem(Poly(curve,x,y,domain=QQ_I)).is_zero
def rk(V):
    from sympy.polys.matrices import DomainMatrix
    return DomainMatrix.from_Matrix(V).to_field().rank()
print("dimensions",M.shape, "rank",rk(M), "augmented rank",rk(M.col_join(row)))
assert rk(M)==rk(M.col_join(row))==M.cols-2
def gap(t):
    x=[0]+[Rational(a,i) for i,a in enumerate(t,1)]
    a=sum(x)
    e=sum(i**3*y**2 for i,y in enumerate(x))
    c=sum((i+j)*(i*i+i*j+j*j)*x[i]*x[j]*x[i+j]
          for i in range(1,len(x)) for j in range(1,len(x)-i))
    return 2*a*e-c
t=(101,1,0,1)
u=sorted(t,reverse=True)
print(t,gap(t),u,gap(u),"difference",gap(t)-gap(u))
assert 0 < gap(t) < gap(u)

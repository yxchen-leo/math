"""Exact small-degree certificates for the incomplete beta calculation.

Python 3 and SymPy. P stands for pi. b_m = Cl_m(pi/3), z_m = zeta(m).
The finite matrices are over Q; no numerical special function is called.
"""
from math import comb, factorial
from sympy import (Matrix, Rational as Q, S, symbols, I, expand, re, im, zeros,
                   linsolve, bernoulli)

P, X = symbols("P X", real=True)
def z(r):
    if r % 2:
        return symbols("z"+str(r), real=True)
    return abs(bernoulli(r)) * 2**(r-1) * P**r / factorial(r)
def b(r):
    return symbols("b"+str(r), real=True)
def rhs(n, sign):
    # The polynomials in X are evaluated at x=1,y=X.
    part = re if sign == 1 else im
    log = [0, I*P*(X-1)/3] + [
        (-1)**j*z(j)*(1+X**j-(1+X)**j)/j for j in range(2,n+1)]
    E = [S.One]
    for j in range(1,n+1):
        E.append(expand(sum(h*log[h]*E[j-h] for h in range(1,j+1))/j))
    return [part(E[n].coeff(X,j)) for j in range(n+1)]
def slope(n, sign):
    # Only used for odd n in the real part and even n in the imaginary part.
    assert (sign==1) == (n%2==1)
    part = re if sign == 1 else im
    a = -I*P/3
    li = Q(1,2)*(1-Q(2)**(1-n))*(1-Q(3)**(1-n))*z(n) if sign==1 else I*b(n)
    return expand(part(-a*a**(n-1)/factorial(n-1) + (-1)**(n-2)*li
           - sum((-1)**k*a**(n-2-k)*z(k+2)/factorial(n-2-k) for k in range(n-1))))
def systems(n, sign, with_slope):
    basis = [Matrix.eye(n).row(i) for i in range(n)] + [zeros(1,n)]
    matrix = []
    names = []
    for j in range(n//2+1):
        matrix.append(basis[j]+sign*basis[n-j])
        names.append("r"+str(j))
    for j in range(n):
        matrix.append(basis[j]+sign*sum(
            ((-1)**(n-1-h)*comb(n-1-h,j-h)*basis[h] for h in range(j+1)),zeros(1,n)))
        names.append("v"+str(j))
    if with_slope:
        matrix.append(basis[1])
        names.append("a1")
    M = Matrix.vstack(*matrix)
    if sign==1:
        goal = Matrix([-(n-1-j)*(-1)**(n-2-j)*2**j if j<n-1 else 0 for j in range(n)])
    else:
        goal = Matrix([-Q(factorial(n-1),2**(n-1))*(-1)**(n-1-j)*2**j for j in range(n)])
    return M, names, goal
def solve(n, sign):
    with_slope = ((sign==1) == (n%2==1))
    M,names,goal=systems(n,sign,with_slope)
    r = rhs(n,sign)
    a1 = slope(n,sign) if with_slope else S.Zero
    data = Matrix([r[int(k[1:])] if k[0]=='r' else (a1 if k=='a1' else 0) for k in names])
    for v in M.T.nullspace():
        assert expand(v.dot(data)) == 0
    sol = linsolve((M.T,goal))
    desc = ('G' if sign==1 else 'L')+str(n)
    print(desc,'rank',M.rank(),'/',n)
    if not sol:
        for v in M.nullspace():
            print('   free direction',list(v),'change',v.dot(goal))
        return None
    lam = Matrix(next(iter(sol)))
    lam = lam.subs({k:0 for k in lam.free_symbols})
    assert M.T*lam==goal
    output = expand(lam.dot(data))
    print('   lambda',[(k,c) for k,c in zip(names,lam) if c])
    print('   result',output)
    return output

def weight_eight(sign):
    # The extra variable a3 in the imaginary part, a2 in the real part.
    n=8
    M,names,g=systems(n,sign,sign<0)
    j = 3 if sign<0 else 2
    r = rhs(n,sign)
    a1 = slope(n,-1) if sign<0 else 0
    W,T = symbols('W T',real=True)
    extra = -W/144 + Q(15,4)*a1 if sign<0 else (T/2+(P/3)**8/64)/120
    A=M.col_join(Matrix.eye(n).row(j))
    data=Matrix([r[int(k[1:])] if k[0]=='r' else (a1 if k=='a1' else 0) for k in names]+[extra])
    assert M.rank()==7 and A.rank()==8
    sol=Matrix(next(iter(linsolve((A.T,g)))))
    lam=sol.subs({k:0 for k in sol.free_symbols})
    assert A.T*lam==g
    value=expand(lam.dot(data))
    target=(Q(35,16)*W-Q(2835,2)*b(8)-Q(4753,1296)*P**5*z(3)
            -Q(1435,36)*P**3*z(5)-Q(735,2)*P*z(7) if sign<0 else
            Q(33623,8164800)*P**8-Q(8,9)*P**2*z(3)**2+32*z(3)*z(5)-Q(3,20)*T)
    assert expand(value-target)==0
    print('Weight 8 with one extra moment',value)
def double_boundary():
    # R=Re Li_{7,1}(exp(i*pi/3)), D=zeta(5,3) with first index largest.
    R,D=symbols("R D",real=True)
    alpha=P/3
    e=lambda j:(-I*alpha)**j/factorial(j)
    z1=lambda k:Q(k,2)*z(k+1)-sum(z(k-j)*z(j+1) for j in range(1,k-1))/2
    im7=(2*P)**7*bernoulli(7,Q(1,6))/(2*factorial(7))
    assert im7==Q(91,314928)*P**7
    a2=expand(re(-alpha**2*e(6)/2-I*alpha*(
        sum((-1)**k*e(5-k)*z(k+2) for k in range(6))+I*im7)
        +sum((-1)**k*e(5-k)*z1(k+2) for k in range(6))+R))
    assert expand(a2-R-z(3)*z(5)+P**2*z(3)**2/36+Q(1697,18895680)*P**8)==0
    M,names,goal=systems(8,1,False)
    A=M.col_join(Matrix.eye(8).row(2))
    sol=Matrix(next(iter(linsolve((A.T,goal)))))
    lam=sol.subs({k:0 for k in sol.free_symbols})
    assert A.T*lam==goal
    r=rhs(8,1)
    value=expand(lam.dot(Matrix([r[int(k[1:])] if k[0]=='r' else 0 for k in names]+[a2])))
    assert expand(value-Q(1080479,15552)*z(8)-P**2*z(3)**2/9+36*R+4*z(3)*z(5))==0
    # The value of R is proved independently in cubic_certificate.py.
    result=expand(value.subs(R,(Q(799331,5184)*z(8)-7*D-125*z(3)*z(5))/270))
    assert expand(result-Q(140879,2880)*z(8)-Q(38,3)*z(3)*z(5)
                  -Q(2,3)*z(2)*z(3)**2-Q(14,15)*D)==0
    print('Weight 8, second boundary coefficient',a2)
    print('Weight 8, with the cubic identity',result)

if __name__=='__main__':
    L = {n:solve(n,-1) for n in (2,4,6,8)}
    G = {n:solve(n,1) for n in range(2,10)}
    assert L[8] is None and G[8] is None
    for e in [
        L[2]+b(2),
        L[4]+Q(9,2)*b(4)+P*z(3)/2,
        L[6]+Q(135,2)*b(6)+Q(35,36)*P**3*z(3)+Q(15,2)*P*z(5),
        G[2]-P**2/18,
        3*G[3]+4*z(3),
        12*G[4]-41*z(4),
        3*G[5]+19*z(5)+2*z(2)*z(3),
        144*G[6]-2029*z(6)-192*z(3)**2,
        24*G[7]+493*z(7)+48*z(2)*z(5)+164*z(3)*z(4),
        216*G[9]+13921*z(9)+1296*z(2)*z(7)+6087*z(3)*z(6)+4428*z(4)*z(5)+192*z(3)**3]:
        assert expand(e)==0, expand(e)
    weight_eight(-1)
    weight_eight(1)
    print("All 12 evaluations verified over Q.")
    double_boundary()

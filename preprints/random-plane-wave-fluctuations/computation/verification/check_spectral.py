"""Exact coefficient, rank and normalization checks. No approximate integrals."""
from fractions import Fraction as F
from math import comb, factorial, prod

if not __debug__:
    raise RuntimeError("Run this file with assertions enabled.")

def moment(j):
    # E[S G_1^(2j)] / E[S] for S=norm of two independent standard normals.
    radial = prod(range(3, 2*j+2, 2))
    return F(radial * comb(2*j,j), 4**j)

def hermite(j):
    return sum(F((-1)**(j-i)*factorial(2*j), 2**(j-i)*factorial(j-i)*factorial(2*i))*moment(i)
               for i in range(j+1))

def balanced(q):
    # Coefficient of s^q t^q of the degree 2q exponential series, divided by m.
    value = F()
    for i in range(q+1):
        v = F((-1)**(q-i),2**(q-i)*factorial(q-i))
        u = F((-2)**i,factorial(2*i))*hermite(i)
        coeff = sum((-1)**j * comb(2*i,j)*comb(2*(q-i),q-j) for j in range(q+1))
        value += v*u*coeff
    return value

def harmonic_rank():
    # 1, i cos, i sin, -cos^2, -cos sin, i cos^3 / 12
    # Coordinates: 1, i cos, i sin, cos(2t), sin(2t), i cos(3t).
    cols = [[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,1,0,0,0],
            [-F(1,2),0,0,-F(1,2),0,0],[0,0,0,0,-F(1,2),0],
            [0,F(1,16),0,0,0,F(1,48)]]
    assert all(not cols[j][i] for j in range(6) for i in range(j+1,6))
    return prod(col[j] for j,col in enumerate(cols))

def main():
    assert [moment(j) for j in range(4)] == [1,F(3,2),F(45,8),F(525,16)]
    assert [hermite(j) for j in range(4)] == [1,F(1,2),-F(3,8),F(15,16)]
    coeffs = [balanced(q)/comb(2*q,q) for q in range(4)]
    assert coeffs == [1,0,-F(1,48),F(1,120)]
    c4 = factorial(4)*comb(4,2)*F(1,8)*coeffs[2]**2/4
    assert c4 == F(1,512)
    assert 512*c4 == 1  # polar integration factor 2, log R / log E tends to 1/2
    assert harmonic_rank() == F(1,192)
    # The cubic term in exp(t p)-1-(tp/2)(exp(tp)+1).
    assert [F(1,factorial(j))-F(1,2*factorial(j-1))-(F(1,2) if j==1 else 0)
            for j in (1,2,3)] == [0,0,-F(1,12)]
    print("Balanced spectral values divided by m, degrees 0,2,4,6:",
          ", ".join(map(str,coeffs)))
    print("Fourth covariance coefficient times pi^2:", c4)
    print("Log R and log E variance coefficients times pi:", 2*c4,c4)
    print("Limiting six-vector determinant in the specified basis:",harmonic_rank())

if __name__ == "__main__":
    main()

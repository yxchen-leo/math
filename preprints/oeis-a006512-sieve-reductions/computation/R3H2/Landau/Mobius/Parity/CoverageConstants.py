"""Rational bounds for the unconditional certificates of variation.
The asymptotic sieve estimates are mathematical inputs, not tested here.
"""
from RoughConstants import Q, dickman_hi, precise_euler

def lowlog(x):
    z=(x-1)/(x+1)
    assert 0<z<1
    return 2*sum(z**j/j for j in range(1,18,2))

def check():
    rho=dickman_hi()
    g=Q(5614,10000)
    assert g < precise_euler()[0]
    assert 2*rho(5)/(6*g)<Q(1,100)
    assert 2*rho(9)/(10*g)<Q(1,10**8)
    assert lowlog(Q(2))>Q(69,100)
    assert lowlog(Q(27,11))>Q(89,100)
    assert lowlog(Q(3,2))>Q(2,5) and lowlog(Q(9,7))>Q(1,4)
    D=Q(27,100)
    assert 6*Q(43,1000)<D and D<Q(11,40)
    t=Q(69,200)*Q(89,100)*(g*Q(99,100)*Q(1000,43)-2/D)
    assert t>Q(169,100)
    # q has one small factor, and the other endpoint has a tiny factor.
    sq=Q(4986,2490)
    assert 2<sq<3
    assert Q(2*10**4,5615)*lowlog(sq-1)/sq > Q(4,1000)
    assert Q(4,1000) - 2*Q(1,10**8) > Q(3,1000)
    assert Q(4986,10**4)+Q(3,10**4)+Q(45,10**5)+Q(10,10**12)+Q(5,10**5)<Q(1,2)
    assert 1/Q(35,10**5)<3000
    lo=Q(3,1000)*Q(1,10)/(Q(249,1000)*Q(1,10**12)*3000)
    assert lo>400000 and Q(2)**2/Q(1,100)**2==40000
    print("abundance relative to W/L^2 >",float(t),
          "comparison lower coefficient >",float(lo))

if __name__ == '__main__':
    check()

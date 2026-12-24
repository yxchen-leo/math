"""A 2-division obstruction for one curve with a point of order 35.
Data from Mark van Hoeij via the public point census 1.35.8.a,
revision dca0c196ae2bc3ffc09319b03171bba7323c1d16.
Does not preclude other constructions of 35-gons.
"""
from check66 import eval_at

f = [5,-5,-25,35,19,-55,36,-10,1]
b = [19874313,-55087057,-1769847,142255908,-176522660,94140546,-23700592,2243438]
c = [45532,-126196,-4066,325890,-404375,215651,-54291,5139]

def rem2(u,v):
    while u and u.bit_length() >= v.bit_length():
        u ^= v << (u.bit_length()-v.bit_length())
    return u

u = sum((a%2)<<i for i,a in enumerate(f))
# An integer bit mask stands for a polynomial over F_2.
for v in range(2,32):
    assert rem2(u,v)
# No monic divisor of degree 1,...,4. Hence f is irreducible.
assert eval_at(f,27)%29 == 0
assert sum(k*a*27**(k-1) for k,a in enumerate(f) if k)%29 != 0
assert eval_at(b,27)%29 == 2
assert (1-eval_at(c,27))%29 == -12%29
assert all((4*x**3+20*x**2+19*x+4)%29 for x in range(29))
print("Irreducible modulo 2. Simple root 27 modulo 29. No 2-division root modulo 29.")

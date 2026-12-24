"""Rational certificates for the lower Rosser and prime-product tests."""
from fractions import Fraction as Q
from RoughConstants import simplexes

def test(t, cut, sieve_lo, sieve_hi, tail_hi, local_lo, local_hi,
         combined_lo, combined_hi, accept, ratio, target, needed):
    assert t > Q(15,2) and cut >= 2
    # s = 3t/5.  s exp(-Euler) f(s) = 2 sum b_(2i)(s).
    s = 3*t/5
    assert type(s) == Q
    bl,bh = simplexes(s,60000)
    vl,vh = simplexes(t,60000)
    lo,hi = Q(10,3)*sum(bl[1::2]),Q(10,3)*sum(bh[::2])
    tl,tr,tail = sum(vl[1:cut]),sum(vh[1:cut]),Q(10,3)*sum(vh[cut:])
    print('t=',t,'cut=',cut)
    print('S/M bounds',float(lo),float(hi))
    print('tail upper',float(tail),'prediction interval',float(tl),float(tr))
    print('bounds after removing tail',float(lo-tail-1),float(hi-1))
    print('actual cutoff',float(accept),'ratio at upper prediction',float(accept/tr))
    assert sieve_lo < lo and hi < sieve_hi
    assert tail < tail_hi
    assert local_lo < tl <= tr < local_hi
    assert combined_lo < sieve_lo - tail_hi - 1
    assert combined_hi > sieve_hi - 1
    assert ratio*local_hi < accept
    assert accept - target < combined_lo
    assert combined_hi + target <= needed

if __name__ == '__main__':
    test(Q(35,4), 5, Q('4.908355'), Q('4.917140'), Q('0.006751'),
         Q('3.910713'), Q('3.910777'), Q('3.901600'), Q('3.917150'),
         Q('3.91358'), Q('1.0007'), Q('0.01199'), Q('3.92914'))
    test(Q(38,5), 4, Q('4.243682'), Q('4.290829'), Q('0.060221'),
         Q('3.249001'), Q('3.249053'), Q('3.18345'), Q('3.29084'),
         Q('3.33990'), Q('1.0279'), Q('0.15651'), Q('3.44735'))
    print('All bounds follow by rational inequalities.')

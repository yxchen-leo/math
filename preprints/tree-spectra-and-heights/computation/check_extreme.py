"""Rational checks for the equal-length extremal trees. Python 3.10+."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from tree_loss import W_price, binary_log, digits, LN_TWO
from check_reduction import shapes
from check_forest import sides
from tree_loss import loss

if not __debug__:
    raise RuntimeError("Run without -O")


def f(x):
    # Exact 2^(b*f(a/b)), followed by rigorous rational bounds on log_2 / b.
    a,b=x.numerator,x.denominator
    val=Q(2**b*a**a*(b-a)**(b-a),b**b)
    return tuple(u/b for u in binary_log(val))


def intervals():
    P=Q(927,10000)
    B=Q(164,1000)
    assert f(Q(1,3))[1] < P-B/15
    for k in range(3,11):
        n=k+2 if k<=6 else 2*k
        a,b=f(Q(1,n))
        assert b/k < P and (a-f(Q(2,n))[1])*(k-1)/k>B
    assert P>Q(1,11) and 2*P>B
    for k in range(3,7):
        assert f(Q(1,2*(k-1)))[1]/k<P
    for k in [5,6]:
        assert f(Q(1,8))[1]/k < P
        assert (f(Q(1,2*(k-3)))[1]+f(Q(1,16))[1])/(2*k)<P
    c=f(Q(1,4))[0]/2
    assert c>Q(9436,100000)
    assert f(Q(1,4))[1]/5<P/2
    log3=binary_log(Q(3))[1]*LN_TWO[1]
    K=log3**2/(16*LN_TWO[0])
    assert K<Q(109,1000)
    bounds={9:Q(7,10),10:Q(4,5),11:Q(9,10),12:Q(4,5)}
    for m,D in bounds.items():
        L=2*m-3
        assert c*(L-1)-Q(109,1000)*D>P*L-B
        assert 2*c>Q(109,1000)*D
    assert 13**3>2**3*5**3*Q(5,4)
    print("PASS uniform exclusion of k!=2 at m>=9, and the balanced lower bounds at m=9,10,11 and m>=12")


def quartet(weights):
    # The central edge separates the first pair from the last pair.
    w=tuple(weights)
    L=sum(w)+1
    es=(((1,),w[1]),((2,),w[2]),((3,),w[3]),((1,2,3),w[0]),((2,3),1))
    a,b,_=W_price(4,tuple(sorted(es)),L)
    return binary_log(Q(2**L)/b)[0]/2, binary_log(Q(2**L)/a)[1]/2


def canonical(w):
    return tuple(sorted((tuple(sorted(w[:2])),tuple(sorted(w[2:])))))


def all_quartets(m):
    for u,v,z in combinations_with_replacement(range(1,m-2),3):
        t=m-u-v-z
        if t<z:
            continue
        a,b,c,d=[2*j-1 for j in (u,v,z,t)]
        for x,y in sorted(set(canonical(w) for w in [(a,b,c,d),(a,c,b,d),(a,d,b,c)])):
            yield x+y


def small():
    for n,es in shapes(7):
        x=loss(dict(leaves=n,cuts=sides(n,es)),True)
        assert not x["unresolved_competitors"]
        print(n, "leaves",x["sharp_constant_bits_enclosure"],"witness",x["lower_witness"]["marked"])
    print("PASS all shapes for m=3..7")


def compare():
    count=0
    for m in range(8,17):
        a,r=divmod(m,4)
        w=(2*a-1,)*(4-r)+(2*a+1,)*r
        lo,hi=quartet(w)
        pool=list(all_quartets(m))
        assert len(pool)==len(set(pool)) and w in pool
        for v in pool:
            if v!=w:
                assert quartet(v)[1]<lo
            count+=1
        print("m",m,"branch sizes",[(u+1)//2 for u in w],"optimum",digits(lo,hi))
    print("PASS",count,"integer quartet configurations for m=8..16; support check for the analytic comparison")


if __name__=="__main__":
    intervals()
    small()
    compare()

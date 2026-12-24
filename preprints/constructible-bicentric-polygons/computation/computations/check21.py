"""Independent exact check of the algebraic 21-gon seed, using rational polynomials."""
import check66 as K

def check():
    A = K.A
    old = K.M
    K.M = [1,6,-3,-6,1]
    try:
        t = A([0,1])
        b,c = t*t*(t-1),t*(t-1)
        r = (6*t**3-45*t*t+30*t+4)/26
        s = -(3*t-2)*(t*t+4*t-1)/39
        h,d,l = (1-c)**2-4*b, -(1-c)*b, b*b
        def f(x):
            return 4*x**3+h*x*x+2*d*x+l
        def fp(x):
            return 12*x*x+2*h*x+2*d
        assert f(r)==0
        assert 4*f(s)*(12*s+h)==fp(s)**2
        # Check the square of the coordinate of the 7-point on the short model.
        assert f(A(0))==b*b
        for X,Y in ((A(0),A(0)),(b,c*b),(c,(t-1)*c)):
            assert Y*Y+(1-c)*X*Y-b*Y == X**3-b*X**2
        T = (1+K.sqrt(2))*(3-K.sqrt(5))/2
        assert T.inside('0.92214752472','0.92214752473')
        def value(u):
            return K.eval_at(u.p,T)
        assert value(fp(r)).inside('-0.000465','-0.000464')
        assert value(f(s)).inside('0.00000479','0.00000480')
        print("Middle 2-root, real flex and Tate 7-point data verified.")
        j = (h*h-24*d)**3/(h*h*b**3-8*d**3-27*l*l+9*h*d*l)
        assert K.eval_at([-34447407894757376,27021904707584,12470497280,-6416768,1],j)==0
        print("The j-invariant satisfies the same polynomial as point census 1.42.8.a.")
    finally:
        K.M=old

if __name__=='__main__':
    check()

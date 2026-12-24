"""Integer checks for multiscale digit obstructions. No floating point."""
from random import Random


def sigma(A):
    r=0
    while A:
        b=A&-A
        r+=(b.bit_length()-1)*b
        A-=b
    return r


def trajectory(n,x,N):
    y=x
    ans=[(y,0,n+2-y)]
    for t in range(n+1,n+N+1):
        D=t+1-2*y
        y=2*y-t*(D<=0)
        ans.append((y,D,t+2-y))
    return ans


def check(n,x,N):
    a=trajectory(n,x,N)
    A=cases=word=tests=joint=hits=window=0
    for l in range(1,N):
        Y,d,v=a[l]
        m=n+l
        A=2*A+(d<=0)
        if d<=0 or a[l+1][1]>0:
            continue
        C=A+1
        sig=sigma(A)
        assert C*Y==(x<<l)+sig-A*(v-2)
        assert v==d+1
        h=next((j for j in range(2,N-l+1) if a[l+j][1]>0),N-l+1)
        if h>N-l:continue
        cases+=1
        S=J=U=0
        two=(Y&-Y).bit_length()-1
        for H in range(1,min(N-l,max(3*h+6,2*two))+1):
            b=a[l+H][1]>0
            w=a[l+H][2]
            J+=b
            S=2*S+b
            U=2*U+H*b
            Q=1<<H
            if H<=two:
                assert w*Y>=Q*(Y-(v+H-2)*v)
                window+=1
            if H<h or not (b or H==2*h): continue
            hits+=w==2
            assert Q*v==m*S+U+w
            for r in {0,h-2}:
                K=Y+r
                E=U-(2+r)*S+w
                assert E>0 and E<=(h-1-r)*(Q>>(h-1))+w
                assert Q*v==(K+v)*S+E
                assert S<=Q>>(h-1)
                L=budget=0
                for q in range(1,5):
                    L=(Q**(q-1))+S*L
                    budget=J*(budget+K.bit_count())
                    M=K*S*L
                    err=v*S**q+E*L
                    assert Q**q*v-M==err>0
                    assert M.bit_count()<=budget
                    assert (err<<M.bit_count())>=Q**q
                    assert err<=v*((Q>>(h-1))**q)+2*E*(Q**(q-1))
                    t=q*H-(err-1).bit_length()
                    if t>0:
                        assert (M>>(q*H-t))%(1<<t)==(1<<t)-1
                        word+=1
                    tests+=1
            Z=((x<<l)+sig+2*A)*S+C*(U-2*S+w)
            assert Z==C*Q*v-v*S
            L=B=0
            for q in range(1,5):
                L=(C*Q)**(q-1)+S*L
                B=C.bit_count()**(q-1)+J*B
                assert (C*Q)**q*v==Z*L+v*S**q
                assert (Z*L).bit_count()<=Z.bit_count()*B
                assert v.bit_length()+Z.bit_count()*B>q*(h-1)
                joint+=1
    return cases,tests,word,hits,window,joint


if __name__=="__main__":
    rng=Random(177356)
    results=[]
    for n in range(1,41):
        for x in range(1,n+1):
            results.append(check(n,x,100))
    for a in [16,30,64,96,200,512]:
        for x in [1,3,10]:
            for d in [1,3,11,1<<(a//3),1<<(2*a//3)]:
                m=(x<<a)+d-1
                results.append(check(m-a,x,3*a+16))
    print("seeds, starts, tests, bit runs, targets, divisible Y, joint tests")
    print(len(results),*map(sum,zip(*results)))
    print("ok")

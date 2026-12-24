"""Integer checks for diagonal sampling and a family with no small top prefix."""
from itertools import product


def check_identities():
    steps=0
    grids=0
    for h in range(1,8):
        for word in product((-1,1),repeat=h):
            a=b=0
            for i,s in enumerate(word):
                a=2*a+s
                b=2*b+i*s
            assert a%2
            for m in range(1,19):
                d=m+1-2*((5*m+2)%m+1)
                y=d
                for i,s in enumerate(word):
                    y=2*y+(m+i)*s
                assert y==(d<<h)+m*a+b
                steps+=1
                for j in range(1,7):
                    u=j-h
                    if u<0:
                        assert (y-(m*a+b))%(1<<j)==0
                    else:
                        carry=(((d%(1<<u))<<h)+((m*a+b)%(1<<j)))>>j
                        assert (y>>j)-((m*a+b)>>j)==(d>>u)+carry
                        assert ((y-(m*a+b))%(1<<j))==((d%(1<<u))<<h)
            for l in range(5):
                for m in range(1<<l):
                    for k in range(1,5):
                        q=1<<k
                        values=[(a*(m+(i<<l))+b)%(q<<l) for i in range(q)]
                        assert sorted(v>>l for v in values)==list(range(q))
                        assert all((v-values[0])%(1<<l)==0 for v in values)
                        grids+=1
    print("signed paths",steps,"conditional grids",grids)


def cycle(h):
    """Successive labels of an Euler tour of the binary de Bruijn graph."""
    left=[2]*(1<<(h-1))
    mask=len(left)-1
    stack=[(0,-1)]
    labels=[]
    while stack:
        x,i=stack[-1]
        if not left[x]:
            stack.pop()
            if i>=0:
                labels.append(i)
            continue
        left[x]-=1
        j=left[x]
        stack.append((((x<<1)|j)&mask,j))
    labels.reverse()
    assert len({tuple((labels+labels)[i:i+h]) for i in range(len(labels))})==1<<h
    return labels


def check_example(a,h):
    c=cycle(h)
    n=1<<a
    for j in range(a):
        if c[j%len(c)]:
            n|=1<<j
    hi=(a+1)//2
    wid=a-hi+1
    assert h<=hi
    samples=sorted(((n>>(j-h))%(1<<h)) for j in range(hi,a+1))
    counts=[0]*(1<<h)
    for u in samples:
        counts[u]+=1
    assert max(counts)-min(counts)<=1 and min(counts)>0
    y=1
    for t in range(1,a//3+1):
        m=n+t
        d=m+1-2*y
        assert d==m+1-(1<<t) and 1000*d>999*m
        # The same shifts at all j>=hi move points by less than one mesh cell.
        assert abs(d-n)*(1<<h)<1<<hi
        y=(2*y)%m
        assert y==1<<t
    print("offset bits",a+1,"steps",a//3,"mesh",h,"samples",wid,
          "per bin",min(counts),max(counts))


if __name__=="__main__":
    check_identities()
    for args in [(128,4),(4096,8),(16384,10)]:
        check_example(*args)

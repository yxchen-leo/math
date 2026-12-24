"""Search for a forbidden binary word of the valuation stream.
At a division by 2**k write k-1 zeros and then the parity of the
quotient. Between divisions track the input modulo 3. A 1 is a marker
of an event boundary, regardless of the 2-part of the clock.
"""
from collections import deque

def step(U,W,R,state,bit):
    m,z,d=state
    # The potential divisor 2**(d+1) is known to divide m.
    a=1<<(d+1)
    if m%a:return ()
    z=z*pow(2,-1,U)%U
    if bit==0 and a>=W:return None
    if bit==0 and m%(2*a)==0:
        if a<W:return ((m,z,d+1),)
        return None
    h=2 if bit!=R%2 else 4
    for j in range(1,h):
        if (m+j)%U==0 and z==0:return ()
        z=(z+m+j+R)%U
    if (m+h)%U==0 and z==0:return ()
    return (((m+h)%(W*U),z,0),)

def kill(Rs,W=8,U=3,stop=1000000):
    starts=frozenset((r,(m,z,0)) for r in Rs for m in range(0,W*U,2) for z in range(U) if m%U or z)
    queue=deque([(starts,'')])
    seen={starts}
    while queue and len(seen)<stop:
        s,w=queue.popleft()
        for bit in (0,1):
            y=set()
            for r,a in s:
                u=step(U,W,r,a,bit)
                if u is None:break
                for z in u:y.add((r,z))
            else:
                if not y:return w+str(bit)
                v=frozenset(y)
                if v not in seen:seen.add(v);queue.append((v,w+str(bit)))
    return len(seen)
if __name__=='__main__':
    for W in (2,4,8):
        for rs in [[i] for i in range(6)]+[[0,2,4],[1,3,5],list(range(6))]:
            print(rs,W,kill(rs,W),flush=True)

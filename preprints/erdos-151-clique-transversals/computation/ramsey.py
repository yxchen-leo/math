"""Direct checks for the Ramsey input graphs used in the proofs.

The matrix r{n}.txt is from the corresponding public page
https://www.ramseygraphs.org/graph/3-{k}-{n}-1
The code is independent of the repository's checker.
"""
from pathlib import Path
from functools import cache


def check(n,k):
    rows=Path(__file__).with_name(f"r{n}.txt").read_text().split()
    assert len(rows)==n and all(len(s)==n and all(c in "01" for c in s) for s in rows)
    adj=[int(s[::-1],2) for s in rows]
    for a in range(n):
        assert not (adj[a]>>a&1)
        for b in range(n):
            assert (adj[a]>>b&1)==(adj[b]>>a&1)
            if adj[a]>>b&1:
                assert not (adj[a]&adj[b])

    @cache
    def largest(M):
        if not M:
            return 0
        b=M&-M
        a=b.bit_length()-1
        M ^= b
        return max(largest(M),1+largest(M&~adj[a]))
    value=largest((1<<n)-1)
    assert value<k
    print("n",n,"edges",sum(x.bit_count() for x in adj)//2,
          "triangles 0 alpha",value,"R(3,%d) >= %d"%(k,n+1))
    largest.cache_clear()


if __name__=="__main__":
    assert __debug__
    for m,t in ((39,10),(46,11),(52,12),(60,13),(66,14),(73,15)):
        check(m,t)


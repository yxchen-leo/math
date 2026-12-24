from collections import Counter
from math import comb
def verify(X,verbose=False):
 c=X['C']; C=set(c)
 assert len(C)==len(c)>0 and all(w and not (set(w)-set("ab"))for w in C)
 R=Counter()
 for u,a in X['P'].items():
    for v,b in X['Q'].items():
        R[u+v]-=a*b
        R[u+'a'+v]+=a*b
        R[u+'b'+v]+=a*b
 R['']+=1
 assert {w:v for w,v in R.items()if v}=={w:1 for w in C}
 L=max(map(len,c))
 assert sum(1<<(L-len(w))for w in c)==1<<L
 # The Sardinas--Patterson reachability test.
 I={w[:i]for w in C for i in range(1,len(w))}
 followers={u:set()for u in I}
 for w in c:
    for i in range(1,len(w)):followers[w[:i]].add(w[i:])
 roots=set()
 for w in C & I:roots.update(followers[w])
 tried=set();todo=list(roots)
 while todo:
    w=todo.pop()
    if w in tried:continue
    assert w and w not in C
    tried.add(w)
    todo.extend(followers.get(w,()))
    todo.extend(w[i:] for i in range(1,len(w)) if w[:i]in C)
 bad=[]
 for i in range(L+1):
    for j in range(L+1-i):
        have=sum(comb(i+j-len(w),i-w.count('a'))for w in c if w.count('a')<=i and w.count('b')<=j)
        if have>comb(i+j,i):bad.append((i,j,have,comb(i+j,i)))
 assert bad
 if verbose:print('words',len(c),'maxlen',L,'Kraft numerator',1<<L,'Sardinas-Patterson initials',len(roots),'reached',len(tried),'obstructions',bad)
 return bad
if __name__=='__main__':
 import json,sys
 from pathlib import Path
 f=Path(sys.argv[1])if len(sys.argv)>1 else Path(__file__).with_name('code324.json')
 verify(json.loads(f.read_bytes()),True)

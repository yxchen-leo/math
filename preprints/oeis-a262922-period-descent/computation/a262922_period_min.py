"""Finite universal lower bound on 6 T from the L non-reset divisions.
This is the minimum of a necessary covering problem only."""
from a262922_cover_fast import solve
from math import prod
import sys
if __name__=='__main__':
    a,b=map(int,sys.argv[1:3]) if len(sys.argv)>1 else (1,100)
    for L in range(a,b+1):
        val,calls,path=solve(L,period=True)
        print(L,val,calls,','.join(f'{j}:{p}' for j,p in sorted(path)),flush=True)

"""Generate the period-14 variant with local residue tests.
Usage: python -B make_residue.py > residue.c
Run this variant with the same arguments as cycle_split.c.
For reproducibility, leave the branches above the split unchanged.
"""
from make_quick import prefix, source, replace

def generate():
    s=prefix(source)
    s=replace(s,'static void solve(int r){','#include "cycle_residue.h"\nstatic void solve(int r){')
    s=replace(s,'    if(r>=2 && !peak_ok(t))return;',
              '''    if(r>=2 && !peak_ok(t))return;
    if(r<=splitr && r>=3 && r<=5){
        if(!modular_ok(3) || !modular_ok(5) || !modular_ok(7))return;
    }''')
    s=replace(s,'        Wheel wh[17];int count=0;',
              '''        if(r==2 && splitr>=2 && ub-lb>4096){
            if(!modular_ok(3) || !modular_ok(5) || !modular_ok(7))continue;
        }
        Wheel wh[17];int count=0;''')
    s=replace(s,'    solve(n);','    modular_init(3);modular_init(5);modular_init(7);\n    solve(n);')
    return s

if __name__=='__main__':
    print(generate(),end='')

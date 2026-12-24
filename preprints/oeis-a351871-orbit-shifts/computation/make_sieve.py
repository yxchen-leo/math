"""Generate the optional period-14 bit-sieve variant.
Usage: python -B make_sieve.py > cycle_sieve.c
Without this optimization the same search can be performed by cycle_split.c.
"""
from pathlib import Path

source=Path(__file__).with_name('cycle_split.c').read_text(encoding='utf-8-sig')
def replace(s,x,y):
    if s.count(x)!=1:
        raise ValueError('unexpected source')
    return s.replace(x,y)
source=replace(source,'static void solve(int r){','#include "cycle_extra.h"\nstatic void solve(int r){')
source=replace(source,'        for(I f=lb;f<=ub;f++){\n            if(count && !wheel_pass(wh,count,f)){modskips++;continue;}',
'''        Skip64 cursor;
        cursor.on=0;
        if(r==2)initialize64(&cursor,lb,wh,count,t,v,ub-lb+1);
        for(I f=lb;f<=ub;f++){
            if(cursor.on){
                I next=advance64(&cursor,wh,ub);
                if(next>ub){modskips+=ub-f+1;break;}
                require(next>=f);
                modskips+=next-f;
                f=next;
            }else if(count && !wheel_pass(wh,count,f)){modskips++;continue;}''')
if __name__=='__main__':
    print(source,end='')

"""Generate one of the two additional exact variants.
python -B make_quick.py prefix > quick.c
python -B make_quick.py wide   > quick_wide.c
Use the same include directory and command line arguments as cycle_split.
"""
from pathlib import Path
from sys import argv
from make_sieve import source, replace


def prefix(s):
    s=replace(s,'#include "cycle_extra.h"','#include "cycle_extra.h"\n#include "cycle_filter.h"')
    s=replace(s,'        Skip64 cursor;','''        Filter filt;
        if(r==2)prep_filter(&filt,t,v,lb,ub);
        Skip64 cursor;''')
    s=replace(s,'            if(vv.on){','''            if(r==2 && !allow_more(&filt,f))continue;
            if(vv.on){''')
    return s


def wide():
    s=Path(__file__).with_name('cycle_split_wide.c').read_text(encoding='utf-8-sig')
    s=replace(s,'static void lastwide(void){','#include "cycle_jump.h"\nstatic void lastwide(void){')
    s=replace(s,'I cnt=0;\n    for(;;G++){','''I cnt=0;
    Jump jp;
    int jumping=0;
    for(;;G++){
        if(cnt==14 && jactive){
            if(!init_jump(&jp,R,M,A,B,H,G))return;
            jumping=1;
        }
        if(jumping)G=advance_jump(&jp);''')
    s=replace(s,'denom=t->K;pivot=-1;','jactive=0;denom=t->K;pivot=-1;')
    s=s[:s.index('/* An assigned odd d imposes')]+'''#include "cycle_extra.h"
#include "cycle_filter.h"
'''+s[s.index('static int solve2(Table *t){'):]
    s=replace(s,'''        int ndisc=prepareDisc(t,u,hi-lo+1);
        for(I f=lo;f<=hi;f++){
            if(!disc_pass(f,ndisc))continue;
            if(!wheel_pass(wheel,nw,f))continue;''','''        prepare_jump(hi-lo+1);
        Filter filt;
        prep_filter(&filt,t,u,lo,hi);
        Skip64 cursor;
        initialize64(&cursor,lo,wheel,nw,t,u,hi-lo+1);
        for(I f=lo;f<=hi;f++){
            if(cursor.on){
                I next=advance64(&cursor,wheel,hi);
                if(next>hi)break;
                require(next>=f);
                f=next;
            }else if(!wheel_pass(wheel,nw,f))continue;
            if(!allow_more(&filt,f))continue;''')
    return s


if __name__=='__main__':
    print({'prefix':lambda:prefix(source),'wide':wide}[argv[1]](),end='')

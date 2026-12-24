/* Independent analogue of positive.c. Check every fine rectangle whose
   interior can meet (7), including diagonal and boundary rectangles.
   In a diagonal rectangle the bound is only used for its ordered part. */
#define GRID 15000
#define VERT 512
#define main original_audit
#include "extend_audit.c"
#undef main
int main(void){
    make_table();
    I n=0;
    for(I t=9*ONE/100;t+UN<=ONE/5;t+=UN){
        for(I u=2*ONE/15;u<=t && u+UN<=15*ONE/100;u+=UN){
            if(t+3*u>=604*ONE/1000)continue;
            I v=cell(t,u);
            if(v<=0)printf("t %lld u %lld\n",t/UN,u/UN);
            REQ(v>0);
            n+=1;
        }
    }
    printf("positive ordered rectangles %lld\n",n);
    return 0;
}

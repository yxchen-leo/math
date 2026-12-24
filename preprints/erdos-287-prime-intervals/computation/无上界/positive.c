/* The original lower bound before taking a positive part is positive
   throughout this extra region at the 18000 grid. */
#define GRID 18000
#define main old_program
#include "extend.c"
#undef main
int main(void){
    fill();
    Z checked=0;
    for(Z t=9*G/100;t+J<=G/5;t+=J){
       for(Z s=2*G/15;s+J<=low(t,15*G/100);s+=J){
          if(t+J+3*(s+J)>604*G/1000)continue;
          Z v=box(t,s);
          if(v<=0)printf("t %lld s %lld\n",t/J,s/J);
          CHECK(v>0);checked++;
       }
    }
    printf("positive boxes %lld\n",checked);
    return 0;
}

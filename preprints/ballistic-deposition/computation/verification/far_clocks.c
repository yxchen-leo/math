#define main run_two
#include "near_clocks.c"
#undef main
int main(void) {
 d=4; R=2; dep=2; lim=120000;
 qa=pa=3550; la=9888;
 prep();
 req(n==40&&L==48,56);
 expand();
 req(P==lim&&lookupstate(0)!=0,57);
 graph();
 solve(qa/1000.,pa/1000.,la/1000.,145,0);
 free(cols);free(rows);return 0;
}

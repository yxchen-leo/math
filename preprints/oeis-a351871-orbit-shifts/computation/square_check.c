#define main square_main
#include "square.c"
#undef main
extern int scanf(const char*,...);
int main(void){
    G=100001;
    for(;;){
        Big x={{0},LIMBS},y={{0},LIMBS};
        for(int i=0;i<LIMBS;i++)if(scanf("%llu",&x.v[i])!=1)return 0;
        for(int i=0;i<LIMBS;i++)require(scanf("%llu",&y.v[i])==1);
        trim(&x);trim(&y);require(x.n && y.n);
        U g=biggcd(x,y);
        if(x.n==1 && y.n==1){
            U c=direct(x.v[0],y.v[0]);
            require(c==g || (c>G && g>G));
        }
        if(g>G)printf("0\n");
        else if(!next(&x,&y,g))printf("1\n");
        else{
            printf("2 %llu",g);
            for(int i=0;i<x.n;i++)printf(" %llu",x.v[i]);
            printf("\n");
        }
    }
}

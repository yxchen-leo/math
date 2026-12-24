/*
 * Upper bound for (p(1-p))^2 H'' on a rational grid, moduli 3,4,5.
 * C11. No floating point, no logarithm library. See 稠密整数权重.md.
 */
#ifdef MINIMAL_CRT
extern int printf(const char *,...);
extern int atoi(const char *);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
typedef long long Z;
typedef struct { Z a,b,c; } Mass;
enum { M=63, D=5, DEN=400, TERMS=2048 };
static const Z S=1LL<<40, L=1LL<<20, T=1LL<<28;
static Mass tab[M+1][D];
static int d,j;
static Z lt[TERMS],best,models;
static int counts[D], when[D], where_p,where_d;

static int topbit(Z z){
#if defined(__GNUC__) || defined(__clang__)
    return 63-__builtin_clzll((unsigned long long)z);
#else
    int h=0;
    while(z>=2){h++;z>>=1;}
    return h;
#endif
}
static void init_logs(void){
    Z s=0;
    for(int a=0;a<TERMS;a++){
        lt[a]=s/1024;
        s+=(1LL<<30)/(TERMS+a);
    }
}
static Z upper(Mass x){
    if(!x.a)return 0;
    /* Least positive probability >= 20^(-4). A positive numerator
       therefore has at least 22 significant bits. */
    if(x.a<6000000 || x.a>S || x.b>5*S || x.b< -5*S ||
       x.c>24*S || x.c< -24*S)return (1LL<<48);
    int t=topbit(x.a);
    Z ell=(40-t)*726817LL-lt[(int)(x.a>>(t-11))-TERMS];
    Z c=x.c/4096;
    Z upp=(c*(ell+(c<0?-550:550)))/L+131;
    Z b=(x.b<0?-x.b:x.b)-1100;
    b=b>0?b/4096:0;
    Z a=(x.a+64+4095)/4096;
    return upp-(b*b)/a;
}
static int scan(int n,int start){
    if(n>0){
        Z z=0;
        for(int r=0;r<d;r++)z+=upper(tab[n][r]);
        if(z>best){
            best=z;where_d=d;where_p=j;
            for(int r=1;r<d;r++)when[r]=counts[r];
        }
        models++;
        if(32*z>=T)return 0;
    }
    if(n==M)return 1;
    for(int a=start;a<d;a++){
        int v=DEN*j, u=j*(DEN-j);
        for(int r=0;r<d;r++){
            int t=r-a;
            Mass x=tab[n][r],y=tab[n][t<0?t+d:t];
            Z A=(160000-v)*x.a+v*y.a;
            Z B=(160000-v)*x.b+v*y.b+u*(y.a-x.a);
            Z C=(160000-v)*x.c+v*y.c+2*u*(y.b-x.b);
            tab[n+1][r]=(Mass){A/160000,B/160000,C/160000};
        }
        counts[a]++;
        if(!scan(n+1,a))return 0;
        counts[a]--;
    }
    return 1;
}
int main(int argc,char **argv){
    int lo=20,hi=200;
    if(argc==3){lo=atoi(argv[1]);hi=atoi(argv[2]);}
    else if(argc!=1)return 2;
    if(lo<20 || hi>200 || lo>hi)return 2;
    init_logs();
    tab[0][0]=(Mass){1LL<<40,0,0};
    for(d=3;d<=D;d++){
        best=-100*T;models=0;
        for(j=lo;j<=hi;j++){
            if(!scan(0,1)){
                printf("FAIL %d %d %lld\n",d,j,best);
                return 1;
            }
        }
        printf("OK %d %d %d %lld %lld %d %d",d,lo,hi,models,best,where_d,where_p);
        for(int r=1;r<d;r++)printf(" %d",when[r]);
        printf("\n");
    }
    return 0;
}

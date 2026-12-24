/* Independent lower bound for the improvement of the switched upper
   sieve. The third variable is x=(.6-t-u)/v-1, not v. The logarithmic
   minorant of the increments of the lower sieve is exact up to x=4. */
#if __has_include(<stdio.h>)
#include <stdio.h>
#include <stdlib.h>
#else
extern int printf(const char *,...);
extern void exit(int);
extern int atoi(const char *);
#endif
typedef long long I;
#define LOG 1000000000000LL
#define FINE 160000LL
#define REQUIRE(x) do{if(!(x)){printf("Failure line %d\n",__LINE__);exit(1);}}while(0)
#define U 3000
#define C 720000
static int grid,V,unit;
static I tab[C+1];
static int min2(int x,int y){return x<y?x:y;}
static int max2(int x,int y){return x>y?x:y;}
static int ceildiv(I x,int d){return (int)((x+d-1)/d);}
static void logs(void){
    for(I i=2*FINE;i<=C;i++){
        I s=0;
        for(int j=65;j>=1;j-=2)
            s=2*LOG/j+(s*(i-2*FINE)/i)*(i-2*FINE)/i;
        tab[i]=2*FINE*(s*(i-2*FINE)/i)/i;
    }
}
static int level(const int *low,const int *high,int a,int b,int c,int l,int r){
    int z=high[c]+r;
    if(high[a]>l || high[b]+2*z>unit || 5*high[b]+2*z>2*unit)return 0;
    int value=min2((unit+low[b])/2,(2*unit-3*high[b])/2);
    value=max2(value,min2(unit-z,(2*unit+3*(l+low[c]))/5));
    if(high[b]<=unit/4 && z<=3*unit/8)value=max2(value,5*unit/8+low[a]-r);
    return value;
}
/* Subsets are represented by bit masks of the three exponents. */
static int best(int t,int u,int v,int w,int l,int r){
    int T=t+U,S=u+U;
    int low[]={0,t,u,t+u,v,v+t,v+u,v+t+u};
    int high[]={0,T,S,T+S,w,w+T,w+S,w+T+S};
    int e=3*unit/5;
    for(int a=0;a<8;a++){
        if(high[a]>l)continue;
        int other=7^a;
        for(int b=other;;b=(b-1)&other){
            e=max2(e,level(low,high,a,b,other^b,l,r));
            if(b==0)break;
        }
    }
    return e;
}
static I run(int lo,int hi){
    int l=lo*(unit/1000),r=hi*(unit/1000),T=3*unit/5;
    I total=0;
    for(int i=9*grid/100;i<grid/5;i++){
        int t=i*U;
        for(int j=grid/20;j<i;j++){
            int u=j*U;
            int g=T-t-u;
            int cut=max2(3*V/2,ceildiv((I)g*V,u)-V);
            I block=0;
            for(int k=cut;k<9*V/2;k++){
                int v=(int)((I)(g-2*U)*V/(k+V+1));
                int w=ceildiv((I)g*V,k+V);
                int d=best(t,u,v,w,l,r);
                if(d<=T)continue;
                int x=k*(FINE/V)+(k>=2*V?FINE/V:0);
                int y=min2(C,x+(int)((I)(d-T)*FINE/w));
                I add=tab[y]-tab[x]-40;
                if(add>0)block+=add;
            }
            total+=block/V*grid/(g/U)/((i+1)*(j+1));
        }
    }
    return total;
}
int main(int argc,char **argv){
    REQUIRE(argc==6);
    grid=atoi(argv[1]); V=atoi(argv[2]);
    int l=atoi(argv[3]),r=atoi(argv[4]),h=atoi(argv[5]);
    REQUIRE(grid>=1000 && grid<=6000 && grid%100==0 && V>=10 && V<=400 && V%2==0 && FINE%V==0);
    REQUIRE(l>=250 && r<=340 && l<r && h>0 && (r-l)%h==0);
    unit=grid*U;
    logs();
    for(int i=l;i<r;i+=h)
        printf("grid %d V %d range %d %d lower %lld denominator %lld\n",
               grid,V,i,i+h,run(i,i+h),LOG);
    return 0;
}

/* Switched upper sieve at nu in [274,334]/1000.
   Usage: switched M lo hi step, with all nu parameters in thousandths.
   The output is a lower bound divided by SCALE for each interval. */
#include "linear.h"
#define J 120
static int minimum(int a,int b){return a<b?a:b;}
static int maximum(int a,int b){return a>b?a:b;}
static int m,G,T,nu0,nu1;
static int pack(int a,int b,int c,int ac,int bc,int cc){
    int A=a+ac*J,B=b+bc*J,z=nu1+c+cc*J;
    if(A>nu0 || 2*z+B>G || 2*z+5*B>2*G)return 0;
    int d=minimum((G+b)/2,G-3*B/2);
    d=maximum(d,minimum(G-z,(2*G+3*(nu0+c))/5));
    if(B<=G/4 && z<=3*G/8)d=maximum(d,5*G/8-nu1+a);
    return d;
}
/* Put each of t,u,v in one of the three bins.
   A positive answer above T always has nu+c < .4 or <= .4.
   The extra abbreviation is only a rejection of some candidates. */
static int level(int t,int u,int v){
    int best=T;
    for(int i=0;i<=2;i++){
      int a=(i==0)*t,b=(i==1)*t,c=(i==2)*t;
      if(c+nu1>=2*G/5)continue;
      for(int j=0;j<=2;j++){
        int A=a+(j==0)*u,B=b+(j==1)*u,C=c+(j==2)*u;
        int ac=(i==0)+(j==0),bc=(i==1)+(j==1),cc=2-ac-bc;
        if(C+nu1>=2*G/5 || A>nu0 || B>4*G/15)continue;
        best=maximum(best,pack(A+v,B,C,ac+1,bc,cc));
        best=maximum(best,pack(A,B+v,C,ac,bc+1,cc));
        best=maximum(best,pack(A,B,C+v,ac,bc,cc+1));
      }
    }
    return best;
}
static Z sum(void){
    Z total=0;
    for(int i=9*m/100;i<m/5;i++){
      int t=i*J;
      for(int j=5*m/100;j<i;j++){
        int u=j*J,p=t+u;
        int lo=(T-p-2*J)/(6*J),hi=minimum(j,(5*G/8-p)/(3*J));
        for(int k=lo;k<hi;k++){
           int v=k*J,D=level(t,u,v);
           if(D<=T || D<=p+2*J+3*(v+J))continue;
           Z x=ceil_pos((Z)(T-p-v)*H,v);
           Z y=(Z)(D-p-2*J-v-J)*H/(v+J);
           Z shift=(Z)(D-T)*H/(v+J);
           Z d=delta_f(x,y,shift);
           total+=d*m/((Z)(i+1)*(j+1)*(k+1)*(k+1));
        }
      }
    }
    return total;
}
int main(int argc,char **argv){
    CHECK(argc==5);
    m=atoi(argv[1]);
    G=m*J; T=3*G/5;
    int l=atoi(argv[2]),r=atoi(argv[3]),step=atoi(argv[4]);
    CHECK(1000<=m && m<=12000 && m%1000==0);
    CHECK(250<=l && l<r && r<=340 && step>0 && step<=90 && (r-l)%step==0);
    fill();
    for(int i=l;i<r;i+=step){
        nu0=i*(G/1000);nu1=(i+step)*(G/1000);
        Z v=sum();
        printf("grid %d range %d %d lower %lld denominator %lld\n",m,i,i+step,v,SCALE);
    }
    return 0;
}

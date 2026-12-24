/* Independent enclosure. Use the sieve parameter x=(T-t-s)/v-1 as
   integration variable. Sum a step-function lower bound for -F0',
   enumerating all subsets of the prescribed prefix for the level.
   All divisions use integer arithmetic. */
#if __has_include(<stdio.h>)
#include <stdio.h>
#include <stdlib.h>
#else
extern int printf(const char *, ...);
extern void exit(int);
#endif
typedef long long I;
typedef __int128 W;
#define REQ(x) do{if(!(x)){printf("Failed line %d\n",__LINE__);exit(1);}}while(0)
#ifndef GRID
#define GRID 12000
#endif
#ifndef VERT
#define VERT 384
#endif
#define UN 252LL
#define ONE (UN*GRID)
#define T (ONE*3/5)
#define Q 196608LL
#define S 1000000000000LL
#define UNIT 100000000LL
static I mid(I x,I y){return x<y?x:y;}
static I top(I x,I y){return x>y?x:y;}
static I divide(W a, W b){ REQ(b>0);return (I)(a/b-(a%b<0));}
static I up(I a,I b){return (a+b-1)/b;}
/* a/b between 1 and 3. Tail from degree 41 bounded by 1/S.
   Horner downward rounding loses less than 1+3/(1-1/4) units. */
static I logdown(I a,I b){
    REQ(a>=b && a<=3*b && b>0);
    I t=a-b,u=a+b,y=0;
    for(I k=39;k>0;k-=2)y=(2*S)/k+(y*t/u)*t/u;
    return y*t/u;
}
/* sum[k] - sum[j] is a lower bound, in units 1/S, on the
   integral from j/Q to k/Q of -F0'. Use right endpoints for
   x^2(-F0'(x)), left endpoints for the auxiliary integral. */
static I sum[5*Q+1];
static void make_table(void){
    I w=0;
    for(I j=2;j<=5*Q;j++){
        I d=2*S;
        if(j>3*Q){
            I z=j-3*Q;
            w+=logdown(Q+z-1,Q)/(2*Q+z-1);
            I lg=logdown(Q+z,Q)+10;
            d=top(0,2*(S+w)-up(2*j*lg,j-Q));
        }
        sum[j]=sum[j-1]+(d*Q)/((j-1)*j);
    }
}
/* Find a lower bound for an admissible level. A subset with
   two or more selected terms is kept as is. With at most one
   selected term we use the continuation test. */
static I choice(int n,const I *lo,const I *hi){
    I mass=0,e=ONE/2;
    for(int i=0;i<n;i++)mass+=lo[i];
    for(int mask=0;mask<(1<<n);mask++){
        I left=0,right=0,cost=0,passed=0;
        int size=0;
        for(int i=0;i<n;i++){
            if(mask&(1<<i)){size++;left+=lo[i];right+=hi[i];}
            else{cost=top(cost,passed+2*hi[i]);passed+=hi[i];}
        }
        I cap=ONE-cost,trial=0;
        if(size>=2){
            trial=mid((ONE+left)/2,(2*ONE-3*right)/2);
        }else{
            I a=(2*ONE+mass-3*right)/3;
            I b=(8*ONE+3*left)/14;
            I c=(5*ONE+mass)/9;
            I d=(2*ONE-3*(right+hi[n-1]))/2;
            trial=top(mid(a,top(b,c)),mid(b,d));
        }
        e=top(e,mid(cap,trial));
    }
    return e;
}
/* The onset of the third integral in the extended region. */
static I start(I t,I s){
    if(15*s<2*ONE)return 0;
    I d=T-t-s-2*UN,k=s+UN;
    I l=d>=2*k?logdown(d-k,k):-logdown(k,d-k)-10;
    I ans=divide((W)2*ONE*l,d);
    if(t+6*s<ONE){
        I u=ONE-t-4*s;
        ans+=divide(-(W)2*ONE*(logdown(u-s,s)+10),u);
    }
    return ans;
}
static I cell(I t,I s){
    I upper=T-t-s,lower=upper-2*UN;
    if(upper>6*s)return 0;
    I l[3]={t,s,0},h[3]={t+UN,s+UN,0};
    I total=0;
    /* j/VERT <= x <= (j+1)/VERT. */
    for(I j=(lower-h[1])*VERT/h[1];j<5*VERT;j++){
        l[2]=(lower*VERT)/(VERT+j+1);
        h[2]=mid(h[1],up(upper*VERT,VERT+j));
        I e=choice(3,l,h);
        if(15*h[1]<=2*ONE || 15*(h[1]+h[2])<=4*ONE)e=top(e,T);
        I a=j*(Q/VERT),b=a+Q/VERT;
        REQ(j>=VERT/2 && l[2]>0 && l[2]<=h[2] && b<=5*Q);
        I y=2*Q*S/b-19*S/10; /* switch, since F0(x)>=2/x */
        if(e>=T){
            I add=mid(5*Q-b,(e-T)*Q/h[2]);
            y=top(y,sum[b+add]-sum[b]);
        }else{
            I d=up((T-e)*Q,l[2]);
            REQ(b<=3*Q);
            if(a>d){
                I direct=divide(-(W)2*Q*S*d,a*(a-d));
                y=top(y,direct);
            }
        }
        if(j*s<(upper-s)*VERT)y=mid(y,0);
        total+=y;
    }
    I raw=start(t,s)+divide((W)total*ONE,(total>=0?upper:lower)*VERT);
    if(raw<=0)return 0;
    return divide((W)raw*ONE*ONE*UNIT,(W)h[0]*h[1]*S);
}
static I other(I t,I s){
    I l[2]={t,s},h[2]={t+UN,s+UN};
    I e=choice(2,l,h);
    if(e<=T)return 0;
    I j=up((T-t-s)*Q,s);
    if(j>=5*Q)return 0;
    I d=mid(5*Q-j,(e-T)*Q/h[1]);
    I raw=sum[j+d]-sum[j];
    I result=divide((W)raw*ONE*ONE*ONE,(W)h[0]*h[1]*h[1]*(S/UNIT));
    return result;
}
int main(void){
    REQ(GRID%600==0 && GRID>=1200 && GRID<=18000 && VERT>0 && Q%VERT==0 && VERT<=1536);
    make_table();
    I gain=0,aux=0;
    for(I t=ONE*9/100;t<ONE/5;t+=UN){
        for(I s=ONE/20;s<t;s+=UN){
            aux+=other(t,s);
            if(50*s>=3*ONE && 25*(s+UN)<=4*ONE)gain+=cell(t,s);
        }
    }
    printf("grid %d vertical %d lower %lld upper %lld normalization %lld\n",
        GRID,VERT,gain,aux,UNIT*GRID*GRID);
    return 0;
}

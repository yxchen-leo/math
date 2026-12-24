/* Finite cyclic projection with an integer drift check. */
#ifndef LEAN_BUNDLED
#include <stdio.h>
#include <stdlib.h>
#else
extern int printf(const char*,...);extern int fflush(void*);extern int atoi(char*);extern void exit(int);
extern void *calloc(unsigned long long,unsigned long long);extern void free(void*);
#endif
typedef unsigned long long U;
typedef long long I;
#define Q 1000000000LL
static void req(int p,int c){if(!p){printf("error %d\n",c);exit(c);}}
static void*mem(U a,U b){void*p=calloc(a,b);req(p!=0,99);return p;}
static int W,K,cap,n,nh,*ht,*out;
static U *state;
static int ix(U x){
 U z=x*0x9e3779b97f4a7c15ULL;
 z^=z>>32;z=(z*0xbf58476d1ce4e5b9ULL)>>(64-nh);
 while(ht[z]){int i=ht[z];if(state[i]==x)return i;z=(z+1)&((1U<<nh)-1);}
 if(n>=cap){printf("limit=%d\n",n);exit(2);}
 ht[z]=++n;state[n]=x;return n;
}
static U canon(int*v,int a){
 U z=0;
 for(int i=0;i<W;i++)if(v[i]==K+a){
   U l=0,r=0;int k=i,h=i;
   for(int t=0;t<W;t++){
     l=(l<<3)+(v[k]>a?v[k]-a:0);r=(r<<3)+(v[h]>a?v[h]-a:0);
     if(++k==W)k=0;if(--h<0)h=W-1;
   }
   if(l>z)z=l;if(r>z)z=r;
 }
 req(z!=0,41);return z;
}
static void build(void){
 int v[22]={0};
 v[0]=K;
 ix(canon(v,0));
 for(int j=1;j<=n;j++){
   U z=state[j];for(int i=W-1;i>=0;i--){v[i]=z&7;z>>=3;}
   int *p=out+j*(W+1);
   for(int i=0;i<W;i++){
     if(!v[i]){p[i]=j;continue;}
     int a=v[i],l=i==0?W-1:i-1,r=i==W-1?0:i+1,b=v[l],c=v[r];
     int w=a==K;p[W]+=w;
     v[i]++;if(v[l]<a)v[l]=a;if(v[r]<a)v[r]=a;
     p[i]=ix(canon(v,w));
     v[i]--;v[l]=b;v[r]=c;
   }
 }
 free(ht);free(state);
 printf("width=%d depth=%d states=%d\n",W,K-1,n);fflush(0);
}
static I lower(int times){
 I*H=mem(n+1,sizeof(I)),*B=mem(n+1,sizeof(I));
 I lo=0;
 for(int t=0;t<times;t++){
   lo=Q*W+1; I hi=-lo;
   for(int i=1;i<=n;i++){
     int *v=out+i*(W+1);I r=Q*v[W];
     for(int j=0;j<W;j++)r+=H[v[j]];
     B[i]=r/W;
     I f=r-W*H[i];if(f<lo)lo=f;if(f>hi)hi=f;
   }
   if(t%100==99||t==times-1){printf("%d [%lld,%lld] / %lld\n",t+1,lo,hi,Q);fflush(0);}
   I*T=H;H=B;B=T;
   if(hi-lo<=100)break;
 }
 free(H);free(B);return lo;
}
int main(void) {
 W=14; K=5; cap=515000;
 nh=2;while((1<<nh)<2*cap)nh++;
 ht=mem(1<<nh,sizeof(int));
 state=mem(cap+1,sizeof(U));out=mem((U)(cap+1)*(W+1),sizeof(int));
 build();
 req(n==511958,7);
 req(lower(240)==2004784958LL,8);
 free(out);return 0;
}

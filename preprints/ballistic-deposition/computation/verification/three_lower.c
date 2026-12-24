/* Four layers with three edge deficits. See DimensionThree.md. */
#ifdef LEAN_BUNDLED
extern int printf(const char *, ...);
extern void *calloc(unsigned long long, unsigned long long);
extern void free(void *);
extern void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#endif

typedef long long Int;
static const Int scale = 100000000000LL;


static void check(int ok) {
    if (!ok) {
        printf("failed internal check\n");
        exit(2);
    }
}

#define verify(cond) do { if (!(cond)) { printf("line %d\n",__LINE__); check(0); } } while (0)

static Int bigger(Int a, Int b) { return a>b ? a : b; }
static Int smaller(Int a, Int b) { return a<b ? a : b; }
static Int up(Int x, Int y) { return x<0 ? x/y : (x+y-1)/y; }

static Int *zeros(int size) {
    verify(size>0 && size<16000000);
    Int *p = calloc(size,sizeof(Int));
    verify(p != 0);
    return p;
}

#include "grid_bounds.h"

typedef Int I;
#define S scale
#define mn smaller
#define mx bigger
#define allocate zeros
#define HH H
#define KZ (MaxMarks+1)
#define LX (MaxSites+1)
static I tot;
static const int *ed;
static void chk(int ok,int line) {
 if (!ok) { printf("failed test %d\n",line); check(0); }
}
static I inner(int n,int l,int k){return E[n/2][k][l];}

/* Increasing the selected index decreases the cost. */
static I chord(const I *v,int stride,int width,int count,int degrees){
 chk(width>=0&&width<=6&&count>0&&degrees>=0,82);
 for(int i=1;i<=width;i++)chk(v[i*stride]<=v[(i-1)*stride],81);
 if(width==0||degrees>=count*width)return count*v[0];
 I lo=v[0],hi=v[stride*width];
 if(degrees<=0||lo==hi)return count*hi;
 I gap=lo-hi;
 chk(gap>0,18);
 I err=0;
 {
   for(int i=1;i<width;i++){
      err=mx(err,width*(v[i*stride]-hi)-(width-i)*gap);
   }
 }
 return mn(lo*count,count*hi+up(gap*degrees+count*err,width));
}
static I mcoef(I *a,int r,int u){
 I s=a[0];
 for(int j=1;j<=u;j++)s=mn(s,a[j*r]);
 return s;
}
static I coef(I* a,int r,int u,int count,int degrees){
 if(!u||degrees>=count*u)return 0;
 I max=chord(a,r,u,count,degrees);
 if(max>=count*a[0])return 0;
 return (a[0]-a[r*u])/u;
}

static I maxaff(I *q,int width,int r,I a){
 I u=q[width*r];
 for(int i=1;i<=width;i++)u=mx(u,q[(width-i)*r]-i*a);
 return u;
}
static I cc,coef1,coef2;
static void take(I x,I g,int delta,I h){
 if(g<0){x-=g*delta;g=0;}
 if(x<cc||(x==cc&&g+h>coef1+coef2)){cc=x;coef1=g;coef2=h;}
}

/* Apply a two-set inequality with an optional third-deficit credit. */
static void outer(int n,int k,int l,int m,I* v,I* W,int y,I sla,I c,int step){
 int E=inner(n,l,k),T=inner(n,m,k)-E,U=ed[y],H=n*l-E,J=n*y;
 int delta=E-2*n*k+ed[k];
 int de=inner(n,l+1,k)-E;
 chk(T>=0&&T<=n*m&&delta>=0&&0<=de&&de<=2*n&&H>=0,67);
 I w=mcoef(W,step,n);
 I z=(v[0]-v[n*step])/n;
 int cap=mx(0,mn(J,mn(T+delta,(T+delta+U)/2)));
 cc=chord(v,step,n,y,cap);coef1=sla;coef2=0;
 for(int t=0;t<=3;t++){
  I a=t==0?z:t==1?0:t==2?2*w+c:mn(sla,z);
  I off=y*maxaff(v,n,step,a);
  for(int j=0;j<=2;j++){
   I b=j==0?w:j==1?0:mn(w,mx(0,(a-c)/2));
   I r=off-y*de*b-c*H,g=sla+y*b+c;
   I f=2*b+c;
   take(r+a*U+(a+f)*H,g-(a+f),delta,0);
   if(a>=f)take(r+up((a+f)*T+(a-f)*U,2),g-up(a+f,2),delta,(a+f)/2);
   else take(r+a*T+(f-a)*H,g-f,delta,a);
   I j2=mx(a,up(a+f,2));
   take(r+j2*T,g-j2,delta,j2);
   take(r+(a+f)*J,g,delta,0);
   take(r+a*J+f*H,g-f,delta,0);
   take(r+a*T+f*J,g-a,delta,a);
  }
 }
}


/* Reset bound from the degree sums at the two ends of each edge. */
static I reset_edge(I* v,int w,int u,int k){
 I h[22],C=0;
 for(int i=1;i<=u;i++){
    h[i]=up(v[(u-i)*w]-v[u*w],i);
    for(int j=1;j<=i&&i+j<=k;j++)C=mx(C,h[i]+h[j]);
 }
 return up(C,2);
}
/* Partial sums of degrees in B outside A. */
static void tighten(int k,int l,int n,int len,int loss,int *h){
 for(int t=1;t<len;t++)h[t]=0;
 for(int s=1;s<=l-k;s++){
   int t=mx(0,mx(n*(k+s)-inner(n,l,k),0));
   if(k+s<=KZ-1&&HH[n/2][k+s]>0)t=mx(t,HH[n/2][k+s]-l);
   t=mx(t,(n-l+1)*s);
   int U=mn(mn(n*s-t,s*len),loss);
   for(int i=1;i<len;i++)h[i]=mx(h[i],U-i*s);
 }
}
static void improve(I *cost,I *sla,I* v,int w,int len,int loss,int cnt,int *h){
 I a=*cost;
 for(int t=1;t<len;t++){
   I p0=v[len*w],p1=v[(len-t)*w],p2=v[0];
   I m1=up(p1-p0,t),m2=up(p2-p1,len-t);
   if(m2<=m1)continue;
   I off=p0;
   for(int j=1;j<=len;j++)off=mx(off,v[(len-j)*w]-m1*mn(j,t)-m2*mx(j-t,0));
   I r=cnt*off+m1*loss+(m2-m1)*h[t];
   if(r<a){a=r;*sla=m1;}
 }
 *cost=a;
}


/* Upper affine bound for twice the sum of squared exterior multiplicities. */
static int Up[KZ][200],Grad[KZ][200];
static void bound2(int d,int k,int l){
 int n=2*d,r=inner(n,l,k),B=n*l-r,Y=r-2*n*k+ed[k],T=n*l;
 int h[20]={0};
 Grad[k][l]=0;
 for(int di=0;di<=Y;di++){
    int tot=B+di,ans=tot;
    for(int j=1;j<n;j++)h[j]=0;
    for(int t=1;t<=tot;t++){
       int v=mn(tot,mn(n*t,(inner(n,l+t,k)-r+di)/2));
       for(int j=1;j<n;j++)h[j]=mx(h[j],v-t*j);
       if(t>=v&&t>=tot)break;
    }
    for(int j=1;j<n;j++)ans+=2*h[j];
    if(di==0)Up[k][l]=2*ans;
    else Grad[k][l]=mx(Grad[k][l],up(100*(2*ans-Up[k][l]),di));
 }
 chk(T<LX-l,70);
}

static I bound(int d,int K,int L,int M,int R,int it){
 tot=0;
 int n=2*d;
 chk(K>n&&n+K<L&&L<M&&M<R&&R+n+1<LX&&L<200,1);
 int z=R+n+1, w=(M+n+1)*z, sz=(L+n+1)*w;
 int wb=M+1,wb2=(L+1)*wb,db=(n+K+2)*wb2;
 chk((I)sz*6+2*db<47000000,22);
 I *a=allocate(sz),*b=allocate(sz),*ea=allocate(sz),*eb=allocate(sz),*bc=allocate(sz);
 I *bc1=allocate(sz);I *dc=allocate(sz);
 I *bias=allocate(db),*next=allocate(db);
 int maxL=mx((n+1)*L,R);
 dimensions(d,mn(L,MaxMarks),maxL);
 ed=E[d][0];
 for(int i=1;i<=K;i++){
    chk(H[d][i]>=n+i&&ed[i]<=i*mn(n,i-1),78);
    for(int t=H[d][i];t<=R;t++)chk(E[d][i][t]<=n*t&&E[d][i][t]>=2*n*i-ed[i],79);
 }
 for(int k=1;k<K;k++)for(int l=HH[d][k];l+n<L;l++)bound2(d,k,l);
 chk(HH[d][K]<=L,43);
 I val=0;
 for(int ep=0;ep<it;ep++){
  for(int k=K;k>=1;k--){
   int u=mn(n,k-1),lo=n+k-u;
   for(int l=L;l>=HH[d][k];l--){
    int h=k==K?l:mx(HH[d][k+1],l);
    int len=l+n-h;
    int loss=inner(n,l,k)-n*k;
    chk(0<=len&&len<=n&&loss>=0,80);
    int hg[30];tighten(k,l,n,len,loss,hg);
    int extra=(l-k)*ed[k+1]-2*n*k-(l-k-2)*ed[k],param=l-k-2;
    if(l==L||extra<0){extra=param=0;}
    I *v=a+l*w,*P=ea+l*w,*W=bc+l*w;
    I *X=dc+l*w,*q=b+h*w,*Q=eb+h*w;
    for(int m=M;m>=l;m--){
     int y=m-l;
     I *vv=bias+lo*wb2+l*wb+m;
     I C=S+chord(vv,wb2,u,k,ed[k]);I slope=coef(vv,wb2,u,k,ed[k]);
     {
      I b=reset_edge(vv,wb2,u,k);
      I cg=S+k*vv[u*wb2]+b*ed[k];if(cg<C){C=cg;slope=b;}
     }
     for(int r=R;r>=m;r--){
      int j=m*z+r;
      I cost=C,g=slope,g2=0,g3=0;
      int rate=k;
      if(k<K){
        I cmin=mcoef(Q+j,w,len);
        I baseC=chord(q+j,w,len,l-k,loss);
        rate=l;
        g2=l==L?0:coef(q+j,w,len,l-k,loss);
        if(l<L)improve(&baseC,&g2,q+j,w,len,loss,l-k,hg);
        I g2base=g2;
        cost+=baseC;
        I pro=0;
        if(l<L&&y>0){
           {
              pro=S;
              for(int i=0;i<=len;i++){
                I* t=q+j+i*w;
                for(int a1=1;a1<=n;a1++)pro=mn(pro,(t[0]-t[a1*z])/a1);
              }
           }
           if(pro>0)for(int a1=1;a1<=n;a1++)cmin=mn(cmin,mcoef(Q+j+a1*z,w,len));
           outer(n,k,l,m,v+w+j,W+w+j,y,g2,pro,z);
           cost+=cc;
           g2=coef1;if(m<M)g3=coef2;
           g+=y*mcoef(P+w+j,z,n);
           rate=m;
        }
        if(l+n<L){
          I *wc=bc1+h*w+j;
          I cm=mcoef(wc,w,len);
          if(pro>0)for(int u=1;u<=n;u++) cm=mn(cm,mcoef(wc+u*z,w,len));
          I u[20];int r0=inner(n,l,k);
          for(int t=0;t<=len;t++)u[t]=q[j+t*w]-cm*(inner(n,h+t,k+1)-r0);
          I c1=chord(u,1,len,l-k,loss),sc=coef(u,1,len,l-k,loss);
          improve(&c1,&sc,u,1,len,loss,l-k,hg);
          I U=c1+cm*Up[k][l],G=g2+sc+cm*(l-k)-up(Grad[k][l]*cm,100);
          G-=g2base;
          if(G<0){U+=(-G)*(r0-2*n*k+ed[k]);G=0;}
          if(U<=baseC){cost+=U-baseC;g2=G;}
        }
        cost-=cmin*extra;g+=cmin*param;
        if(l<L&&m<M&&r>m){
           int nd=r-m;
           I c4=nd*mcoef(P+j+z,1,n);
           I e4=nd*mcoef(W+j+z,1,n);
           outer(n,k,m,r,v+j+z,X+j+z,nd,g3,0,1);
           g3=coef1;
           cost+=cc;g+=c4;g2+=e4;rate=r;
        }
      }
      I t=up(cost,rate);P[j]=g/rate;W[j]=g2/rate;X[j]=g3/rate;
      if(l<L)t=mx(t,v[j+w]);
      if(m<M)t=mx(t,v[j+z]);
      if(r<R)t=mx(t,v[j+1]);
      chk(0<=P[j]&&P[j]<=S&&0<=W[j]&&W[j]<=S&&0<=X[j]&&X[j]<=S,83);
      chk(-S<=t&&t<=S,84);
      if(l==L)chk(W[j]==0&&X[j]==0,85);
      if(m==M)chk(X[j]==0,86);
      v[j]=t;
      if(k==1&&l<=n+K&&m<=L&&r<=M)next[l*wb2+m*wb+r]=t;
      tot++;
     }
     for(int r=0;r<m;r++){
       int j=m*z+r,t=m*z+m;
       v[j]=v[t];P[j]=P[t];W[j]=W[t];X[j]=X[t];
     }
     for(int r=R+1;r<z;r++){
       int j=m*z+r,t=m*z+R;
       v[j]=v[t];P[j]=P[t];W[j]=W[t];X[j]=X[t];
     }
    }
    for(int m=0;m<=M+n;m++)if(m<l||m>M){
       int x=m<l?l:M;
       for(int i=0;i<z;i++){
         int j=m*z+i,t=x*z+i;
         v[j]=v[t];P[j]=P[t];W[j]=W[t];X[j]=X[t];
       }
    }
    if(l==L)for(int x=1;x<=n;x++)for(int j=0;j<w;j++){v[j+x*w]=v[j];P[j+x*w]=P[j];W[j+x*w]=W[j];X[j+x*w]=X[j];}
   }
   I* t=a;a=b;b=t;t=ea;ea=eb;eb=t;t=bc;bc=bc1;bc1=t;
  }
  val=0;
  I base=next[(n+1)*(wb2+wb+1)];
  for(int l=n+1;l<=n+K;l++)for(int m=l;m<=L;m++)for(int r=m;r<=M;r++){
    int j=l*wb2+m*wb+r;
    val=mx(val,next[j]-bias[j]);bias[j]=next[j]-base;chk(-S<=bias[j]&&bias[j]<=0,87);
  }

 }
 free(dc);free(bc);free(bc1);free(ea);free(eb);free(a);free(b);free(bias);free(next);
 printf("d=%d level rows=%lld cost=%lld scale=%lld\n",d,tot,val,S);
 return val;
}
int main(void){
 chk(bound(2,17,45,84,123,15)==36471284042LL,90);
 chk(bound(3,24,85,154,253,11)==28124030228LL,91);
 return 0;
}

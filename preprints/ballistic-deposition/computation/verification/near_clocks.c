/* A local lower bound on competitors along an optimal ancestry.
   The integer comparison at the end is independent of the iteration used to find the vector. */
#ifndef LEAN_BUNDLED
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#else
extern int printf(const char*,...);extern int fflush(void*);
extern int atoi(char*);extern double atof(char*);
extern void *calloc(unsigned long long,unsigned long long);
extern void free(void*);extern void exit(int);
extern int clock(void);
#endif
static int ticks(void){return (int)clock();}
typedef unsigned long long U;
typedef unsigned __int128 K;
typedef long long I;
static int max(int a,int b){return a>b?a:b;}
static int min(int a,int b){return a<b?a:b;}
static int ab(int z){return z<0?-z:z;}
static void req(int c,int z){if(!c){printf("failure %d\n",z);exit(z);}}
static void *alloc(U n,U s){void *p=calloc(n,s);req(p!=0,90);return p;}
#define D 5
#define M 64
#define SYM 50
static int n,d,R,dep,pts[M][D],dist[M],ax[D],ne[M][M],nb[M][M],deg[M],trans[M][M],L,sy[SYM][M],qlo[M],wh[M];
static int lookup(int *v){
 for(int i=0;i<=n;i++){int j=0;while(j<d&&pts[i][j]==v[j])j++;if(j==d)return i;}
 return -1;
}
static void ptsgen(int t,int s,int u){
 if(s==d){
  if(t)return;
  req(n+1<M,2);
  ++n;for(int j=0;j<d;j++)pts[n][j]=ax[j];dist[n]=u;return;
 }
 for(int i=-t;i<=t;i++){ax[s]=i;ptsgen(t-ab(i),s+1,u);}
}
static void symm(int h,int mask){
 if(h==d){
  int z[D]={0};
  for(int i=0;i<=n;i++){
   z[0]=pts[i][0];
   for(int j=1;j<d;j++)z[j]=(ax[j]>0?1:-1)*pts[i][ab(ax[j])];
   sy[L][i]=lookup(z);req(sy[L][i]>=0,3);
  }
  L++;return;
 }
 for(int x=1;x<d;x++)if(!(mask>>x&1)){
  ax[h]=x;symm(h+1,mask|(1<<x));ax[h]=-x;symm(h+1,mask|(1<<x));
 }
}
static void prep(void){
 req(d>=2&&d<=4&&dep>=1&&dep<=2,4);
 for(int r=1;r<=R;r++)ptsgen(r,0,r);
 int z[D]={0};
 for(int i=0;i<=n;i++){
  for(int j=0;j<=n;j++){
   int t=0;
   for(int a=0;a<d;a++){t+=ab(pts[i][a]-pts[j][a]);z[a]=pts[i][a]+pts[j][a];}
   ne[i][j]=t==1;
   if(t==1)nb[i][deg[i]++]=j;
   trans[i][j]=lookup(z);
  }
  wh[i]=i==0?0:pts[i][0]<0?1:pts[i][0]>0?2:3;
  qlo[i]=2-dep;
 }
 symm(1,0);
 req(2*d==deg[0]&&n<64&&L<=SYM,5);
}
static int at(K x,int i){return (x>>(2*i))&3;}
static K entry(K a,int i,int x){return a|((K)x<<(2*i));}
static void values(K a,int*v){for(int i=0;i<=n;i++)v[i]=at(a,i);}
static K canon(K a){
 K best=a;
 for(int p=1;p<L;p++){
   K r=a&3,b=a&~(K)3;
   while(b){
    int i=((U)b?__builtin_ctzll((U)b):64+__builtin_ctzll((U)(b>>64)))/2;
    int w=at(b,i);r=entry(r,sy[p][i],w);
    b-=entry(0,i,w);
   }
   if(r<best)best=r;
 }
 return best;
}
/* Frequency and radius scores only choose a finite set and a projection.
   Every projection is tested in smaller() and every row is tested in check(). */
static int radiusScore(int i,int x){return 20*x-22*dist[i]-7*pts[i][0];}
/* Encodings at the current decision time. Values 1..3 are heights -1,0,1 and zero means unknown.
 * At the center store a lower bound just before its proposed clock. */
static int grow(int *v,int b,K *z){
 if(b){
   if(v[b]>=1)return 0;
   for(int j=0;j<deg[b];j++){
     int k=nb[b][j];
     if(k&&v[k]>=2)return 0;
   }
 }
 K a=b?v[b]:1;
 for(int i=1;i<=n;i++){
  int u=trans[b][i];
  if(u>=0){
    int m=(u?v[u]:2)-(b==0);
    if(m>qlo[i])a=entry(a,i,m);
  }
 }
 *z=a;return 1;
}
static int upd(int *v,int i){
 int a=v[i]?(v[i]+1):0;
 for(int j=0;j<deg[i];j++)a=max(a,v[nb[i][j]]);
 if(dist[i]==1&&a>2)return -1;
 a=min(a,3);
 return a>max(qlo[i],v[i])?a-v[i]:0;
}
typedef struct node{K a;U scale;int ix,loc;} Node;
static Node *Z;
static int *table,*heap,*order,H,count,nt,cap,P,lim;
static U hashkey(K a){U x=(U)a*0x9e3779b97f4a7c15ULL+(U)(a>>64)*0xd1b54a32d192ed03ULL;x^=x>>31;x*=0xbf58476d1ce4e5b9ULL;return x^(x>>30);}
static int find(K a,int insert){
 U t=hashkey(a)&(nt-1);
 while(table[t]){
   int i=table[t];
   if(Z[i].a==a)return i;
   t=(t+1)&(nt-1);
 }
 if(!insert)return 0;
 req(count+1<cap,41);
 table[t]=++count;
 Z[count].a=a;return count;
}
static int above(int i,int j){
 return Z[i].scale>Z[j].scale || (Z[i].scale==Z[j].scale&&i<j);
}
static void swap(int i,int j){int t=heap[i];heap[i]=heap[j];heap[j]=t;Z[heap[i]].loc=i;Z[t].loc=j;}
static void add(K a,U prob){
 int i=find(canon(a),1);
 if(Z[i].ix)return;
 if(!Z[i].loc){heap[++H]=i;Z[i].loc=H;}
 if(Z[i].scale<((U)1<<61))Z[i].scale+=(prob?prob:1);
 int w=Z[i].loc;
 while(w>1&&above(i,heap[w/2])){swap(w,w/2);w/=2;}
}
static int pop(void){
 int i=heap[1];
 order[++P]=i;Z[i].ix=P;
 swap(1,H--);Z[i].loc=0;
 int w=1;
 while(2*w<=H){
   int u=2*w;
   if(u<H&&above(heap[u+1],heap[u]))u++;
   if(!above(heap[u],heap[w]))break;
   swap(w,u);w=u;
 }
 return i;
}
/* Prioritize states with large incoming weights. Use no randomness. */
static void expand(void){
 cap=lim*max(12,d*6)+4000;
 nt=1;while(nt<cap*2)nt*=2;
 Z=alloc(cap,sizeof(Node));table=alloc(nt,sizeof(int));heap=alloc(cap,sizeof(int));order=alloc(lim+1,sizeof(int));
 add(0,1ULL<<60);add(1,1ULL<<60);
 int v[M],m[M];
 int wt[4]={4*d,4*d,2,4};
 while(P<lim&&H){
   int i=pop();
   K a=Z[i].a;values(a,v);int k=0;
   for(int b=1;b<=n;b++){m[b]=upd(v,b);k+=m[b]!=0;}
   U den=4*(k+3*d-1);
   for(int b=0;b<=2*d;b++){
     K r;
     if(grow(v,b,&r))add(r,Z[i].scale/den*wt[wh[b]]);
   }
   for(int z=1;z<=n;z++)if(m[z]>0)add(a+entry(0,z,m[z]),Z[i].scale/den*4);
 }
 printf("d=%d R=%d depth=%d sites=%d sym=%d explored=%d selected=%d time=%d\n",d,R,dep,n,L,count,P,ticks());fflush(0);free(heap);
}

static int lookupstate(K a){return Z[find(canon(a),0)].ix;}
/* The target must be below the offered configuration after a symmetry. */
static int smaller(K a,int y){
 req(1<=y&&y<=P,59);
 K b=Z[order[y]].a;
 for(int p=0;p<L;p++){
   int j=0;while(j<=n&&at(a,j)>=at(b,sy[p][j]))j++;
   if(j==n+1)return y;
 }
 req(0,61);return 0;
}
static int project(K a){
 int i=lookupstate(a);if(i)return i;
 int ids[M],cost[M],c=0;
 for(int j=1;j<=n;j++)if(at(a,j)){
   int z=radiusScore(j,at(a,j)),t=c++;
   while(t>0&&cost[t-1]>z){ids[t]=ids[t-1];cost[t]=cost[t-1];t--;}
   ids[t]=j;cost[t]=z;
 }
 
 for(int j=0;j<c;j++){
   int b=ids[j];
   if(j==0){
     for(int t=0;t<min(3,c);t++){
       int r=ids[t];
       for(int v=1;v<=at(a,r);v++){
        i=lookupstate(a-entry(0,r,v));if(i)return i;
       }
     }
   }
   a-=entry(0,b,at(a,b));
   i=lookupstate(a);if(i)return i;
 }
 req(0,45);return 0;
}
typedef struct {int deg,edge,off,keep,aa,zz;} Row;
static int *cols;
static Row*rows;
/* Positive list entries are ordinary transitions and transverse steps.
   A negative list entry permits either a projected update or ignoring that
   event. The center, forward and backward steps are kept separately. */
static void graph(void){
 rows=alloc(P+1,sizeof(Row));cols=alloc((U)(P+1)*(n+1+2*d),sizeof(int));
 int v[M];int cnt=0,drop=0,total=0;
 for(int j=1;j<=P;j++){
   K a=Z[order[j]].a;values(a,v);
   Row *r=&rows[j];
   r->off=cnt;
   for(int b=0;b<=2*d;b++){
     K k;
     if(grow(v,b,&k)){
       int to=smaller(k,project(k));
       if(!b)r->keep=to;
       else if(wh[b]==1)r->aa=to;
       else if(wh[b]==2)r->zz=to;
       else cols[cnt++]=to;
     }
   }
   for(int b=1;b<=n;b++){
     int f=upd(v,b);
     if(f<0)r->deg++;
     if(f<=0)continue;
     total++;
     K x=a+entry(0,b,f);
     int to=lookupstate(x);
     if(to){cols[cnt++]=smaller(x,to);r->deg++;}
     else {
       int y=smaller(x,project(x));
       if(y!=j){cols[cnt++]=-y;r->deg++;}
       drop++;
     }
   }
   r->edge=cnt;
 }
 printf("transitions=%d dropped=%d of %d time=%d\n",cnt,drop,total,ticks());fflush(0);
 free(table);free(Z);free(order);
}
typedef __int128 Wide;
static int qa,pa,la;
static void check(double *F){
 I *A=alloc(P+1,sizeof(I));
 const I B=1000;
 for(int i=1;i<=P;i++){
   req(F[i]>0. && F[i]<1e5,35);
   A[i]=(I)(F[i]*1.e12+.5);
   req(A[i]>0&&A[i]<100000000000000000LL,36);
 }
 I low=9000000000000000000LL;
 int atRow=0;
 for(int i=1;i<=P;i++){
   Row r=rows[i];
   req(r.keep>0&&r.keep<=P&&r.deg>=0&&r.deg<=n,32);
   Wide right=(Wide)qa*pa*A[r.keep]+(Wide)pa*pa*A[r.aa]+(Wide)B*B*A[r.zz];
   for(int j=r.off;j<r.edge;j++){
     int t=cols[j];req(t!=0&&ab(t)<=P,37);
     I u=A[ab(t)];
     if(t<0&&u>A[i])u=A[i];
     right+=(Wide)B*pa*u;
   }
   Wide left=(Wide)(la+B*(1+r.deg))*pa*A[i];
   req(left>right,38);
   if(left-right<low){low=(I)(left-right);atRow=i;}
 }
 req(atRow>0,39);
 printf("Verified %d strict rows, smallest integer surplus %lld at %d\n",P,low,atRow);
 free(A);
}
/* These floating-point operations supply a candidate only. */
static double solve(double q,double p,double lam,int it,int verbose){
 double *F=alloc(P+1,sizeof(double)),*G=alloc(P+1,sizeof(double));
 for(int j=1;j<=P;j++)F[j]=1;
 double hi=0,lo=0;
 for(int t=0;t<it;t++){
   hi=-100;lo=100;
   for(int i=1;i<=P;i++){
     Row r=rows[i];
     double a=q*F[r.keep]+p*F[r.aa]+F[r.zz]/p;
     for(int j=r.off;j<r.edge;j++){int t=cols[j];a+=t<0?(F[-t]<F[i]?F[-t]:F[i]):F[t];}
     double z=a/F[i]-1-r.deg;
     if(i==1&&z>0)lam=0.70*lam+0.30*z;
     if(z<lo)lo=z;if(z>hi)hi=z;
     G[i]=(a+3*F[i])/(lam+4+r.deg);
   }
   if(verbose&&(t%15==0||t==it-1))printf("iter %d bounds %.8f %.8f\n",t,lo,hi);
   double z=1/G[1];
   for(int i=1;i<=P;i++)F[i]=G[i]*z;
   if(hi-lo<1e-9)break;
 }
 check(F);free(G);free(F);
 printf("q=%.6f p=%.6f lambda=%.8f range=%.8f..%.8f time=%d\n",q,p,lam,lo,hi,ticks());fflush(0);
 return hi;
}
int main(void) {
 d=2; R=3; dep=2; lim=350000;
 qa=2080; pa=2080; la=3460;
 prep();
 req(n==24&&L==2,56);
 expand();
 req(P==lim&&lookupstate(0)!=0,57);
 graph();
 solve(qa/1000.,pa/1000.,la/1000.,150,0);
 free(cols);free(rows);return 0;
}

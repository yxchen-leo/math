/* Gap weights split by next step, dimension 3. See DimensionThree.md. */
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
static int orient;
static K canon(K a){
 orient=0;
 K best=a;
 for(int p=1;p<L;p++){
   K r=a&3,b=a&~(K)3;
   while(b){
    int i=((U)b?__builtin_ctzll((U)b):64+__builtin_ctzll((U)(b>>64)))/2;
    int w=at(b,i);r=entry(r,sy[p][i],w);
    b-=entry(0,i,w);
   }
   if(r<best){best=r;orient=p;}
 }
 return best;
}

static int radiusScore(int i,int x){
 int r=dist[i],p=pts[i][0];
 int deg=0;for(int j=0;j<d;j++)deg+=pts[i][j]!=0;
 return (r==1?135:r==2?35:-15)+(x>=2?48:0)+(x==3?5:0)+deg*8-p*14;
}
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
   if(j==0){for(int t=0;t<min(2,c);t++){int r=ids[t];i=lookupstate(a-entry(0,r,at(a,r)));if(i)return i;}}
   a-=entry(0,b,at(a,b));
   i=lookupstate(a);if(i)return i;
 }
 req(0,45);return 0;
}

enum{A=7};
#define IDX ((1U<<21)-1)
typedef unsigned U32;
typedef struct{int deg,off,end;U32 post[A];} Row;
static Row *rows;
static U32 *cols;
static U32 allowed(K x) {
 U32 ret=1;
 for(int b=1;b<A;b++){
    if(at(x,b))continue;
    int valid=1;
    for(int j=0;j<deg[b];j++){int y=nb[b][j];if(y&&at(x,y)>=2){valid=0;break;}}
    ret|=valid<<b;
 }
 return ret;
}
static int perm[8][A];
static U32 package(K x,int y,int optional) {
 req(y>0&&y<=P&&0<=orient&&orient<8,54);
 /* Check the whole dominance relation with the recorded orientation. */
 K target=Z[order[y]].a;
 for(int i=0;i<=n;i++)req(at(x,i)>=at(target,sy[orient][i]),58);
 U32 mask=allowed(x),targetmask=allowed(target);
 for(int c=0;c<A;c++)if((mask>>c)&1U)
     req((targetmask>>perm[orient][c])&1U,59);
 return (U32)y+((U32)orient<<21)+(allowed(x)<<24)+((U32)optional<<31);
}
static void graph(void) {
 req(d==3&&n<=62&&P>0&&(U32)P<IDX&&L==8,52);
 for(int p=0;p<L;p++){
   for(int i=0;i<=n;i++){
     req(0<=sy[p][i]&&sy[p][i]<=n&&pts[i][0]==pts[sy[p][i]][0],63);
     for(int j=0;j<=n;j++){
       req((sy[p][i]==sy[p][j])==(i==j),64);
       req(ne[i][j]==ne[sy[p][i]][sy[p][j]],65);
     }
   }
   for(int b=0;b<A;b++){perm[p][b]=sy[p][b];req(perm[p][b]<A,66);}
 }
 int cnt=0,drop=0;
 rows=alloc(P+1,sizeof(Row));cols=alloc((U)(P+1)*38,sizeof(U32));
 for(int j=1;j<=P;j++){
   K a=Z[order[j]].a;int v[M];values(a,v);
   req(lookupstate(a)==j,82);
   Row *r=rows+j;r->off=cnt;
   for(int b=0;b<A;b++){
      K x;if(grow(v,b,&x)){
        int u=project(x);
        r->post[b]=package(x,u,0);
      }
   }
   U32 mask=allowed(a);
   for(int b=0;b<A;b++)req(((mask>>b)&1)==(r->post[b]!=0),60);
   for(int b=1;b<=n;b++){
     int f=upd(v,b);
     if(f<0)r->deg++;
     if(f<=0)continue;
     req(v[b]+f<=3,61);
     K x=a+entry(0,b,f);
     int to=lookupstate(x);
     if(to){cols[cnt++]=package(x,to,0);r->deg++;}
     else {
       int y=project(x);
       if(y!=j||mask!=allowed(x)){cols[cnt++]=package(x,y,1);r->deg++;}
       drop++;
     }
   }
   req(cnt<38*(P+1)-65,81);r->end=cnt;
 }
 printf("total %d, approx %d\n",cnt,drop);fflush(0);
 free(table);free(Z);free(order);
}
typedef struct { double x[A]; } V;
static int selector(U32 e,int b){return (e>>(24+b))&1;}
static int indexb(U32 e,int b){return perm[(e>>21)&7][b];}

/* Given positive trial weights, verify every inequality over the integers.
   Denominator 2200 clears q=11/4, q^(-1) and lambda=1273/200. */
typedef __int128 Wide;
typedef struct { I x[A]; } Weights;
static void check(const V *F){
 Weights *w=alloc(P+1,sizeof(Weights));
 I smallest=9000000000000000000LL; int atRow=0,atStep=0,claims=0;
 for(int i=1;i<=P;i++){
    for(int b=0;b<A;b++){
       if(!rows[i].post[b])continue;
       double y=F[i].x[b];
       req(y>0&&y<1e5,71);
       I z=(I)(y*1e12+.5);
       req(z>0&&z<100000000000000000LL,72);
       w[i].x[b]=z;
    }
 }
 for(int i=1;i<=P;i++){
   const Row *r=rows+i;
   req(r->deg>=0&&r->deg<=n&&r->end-r->off<=r->deg,73);
   for(int b=0;b<A;b++){
     U32 jump=r->post[b];if(!jump)continue;
     I wb=b==0||wh[b]==1?6050:wh[b]==2?800:2200;
     Wide lhs=(14003+(1+r->deg)*2200)*(Wide)w[i].x[b],rhs=0;
     for(int c=0;c<A;c++)if(selector(jump,c)){
         I a=w[jump&IDX].x[indexb(jump,c)];
         req(a>0,74);
         rhs+=(Wide)wb*a;
     }
     for(int z=r->off;z<r->end;z++){
         U32 x=cols[z]; if(!selector(x,b))continue;
         I a=w[x&IDX].x[indexb(x,b)];
         req(a>0,75);
         if((x>>31)&&a>w[i].x[b])a=w[i].x[b];
         rhs+=(Wide)2200*a;
     }
     req(lhs>rhs,76);
     claims++;
     if(lhs-rhs<smallest){smallest=(I)(lhs-rhs);atRow=i;atStep=b;}
   }
 }
 req(atRow!=0,77);
 printf("Verified %d positive step weights on %d configurations. Smallest integer surplus %lld at (%d,%d)\n",claims,P,smallest,atRow,atStep);
 free(w);
}

static double solve(double q,double p,double lam,int it) {
 V *F=alloc(P+1,sizeof(V)),*G=alloc(P+1,sizeof(V));double wt[A];
 for(int i=0;i<A;i++)wt[i]=i==0?q:wh[i]==1?p:wh[i]==2?1/p:1;
 for(int i=1;i<=P;i++)for(int b=0;b<A;b++)F[i].x[b]=rows[i].post[b]?1.:0;
 double maxval=0;
 for(int t=0;t<it;t++){
   maxval=-100;double minval=100;
   for(int j=1;j<=P;j++){
      Row *r=rows+j;
      V a={0};double *f=F[j].x;
      for(int b=0;b<A;b++){
         U32 x=r->post[b];if(!x)continue;
         double u=0;
         for(int c=0;c<A;c++)if(selector(x,c))u+=F[x&IDX].x[indexb(x,c)];
         a.x[b]=u*wt[b];
      }
      for(int z=r->off;z<r->end;z++){
        U32 x=cols[z];
        V u=F[x&IDX];
        for(int b=0;b<A;b++)if(selector(x,b)){
           double h=u.x[indexb(x,b)];
           if((x>>31)&&h>f[b])h=f[b];
           a.x[b]+=h;
        }
      }
      for(int b=0;b<A;b++)if(r->post[b]){
         double z=a.x[b]/f[b]-1-r->deg;
         if(j==1&&!b&&z>0)lam=.7*lam+.3*z;
         if(z>maxval)maxval=z;
         if(z<minval)minval=z;
         G[j].x[b]=(a.x[b]+3*f[b])/(lam+4+r->deg);
      }
   }
   double scale=1/G[1].x[0];
   for(int j=1;j<=P;j++)for(int b=0;b<A;b++)F[j].x[b]=G[j].x[b]*scale;
   if(t%50==0||t==it-1){printf("%d %.9f .. %.9f time %d\n",t,minval,maxval,ticks());fflush(0);}
   if(maxval-minval<1e-9)break;
 }
 check(F);free(F);free(G);return maxval;
}
int main(void){
 d=3;R=3;dep=2;lim=400000;
 prep();req(n==62&&L==8,79);
 expand();req(P==lim&&lookupstate(0)>0,80);
 graph();
 solve(2.75,2.75,6.36,180);
 free(cols);free(rows);return 0;
}

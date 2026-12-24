/* Integer row cost and pair constraints for threshold 385. Build in the same directory as verify67pair.c */
#include "verify67pair.c"
typedef unsigned long long uw;
#define HIGH 0x8888888888888888ULL
#define ABOVE(x,y) (((y)-(x))&HIGH)
#define LSTATE 60000
typedef struct {uw room; u miss; int p,e;} state;
static state qlist[6][LSTATE];static int qt[6],lim[6],allq;
static int minprice[6][32];
static u fullx[(1<<14)];static int up[16384];
static uw singles[(1<<14)];
static inline int min2(int x,int y){return x<y?x:y;}
static int accept(uw V,u M,int p,int j,int e){
    state *Q=qlist[j];
    for(int k=0;k<qt[j];k++)if(Q[k].p<=p&&Q[k].e<=e&&!(M&~Q[k].miss)&&!ABOVE(Q[k].room,V))return 0;
    for(int k=0;k<qt[j];){
        if(Q[k].p>=p&&Q[k].e>=e&&!(Q[k].miss&~M)&&!ABOVE(V,Q[k].room)){
            Q[k]=Q[--qt[j]];
        }else k++;
    }
    if(qt[j]>=LSTATE)return -1;
    state s={V,M,p,e};Q[qt[j]++]=s;
    return 1;
}
static uw base;
static int qty[6],h,r,xx;static int paid; API void prior(int paidgroups){paid=paidgroups;}
static u hitx;
API void prepare385(int n,int *G,int t,int *X,int *cap,int n3,int n4,int n5,int budget,int e5,int allowance){
    setup(n,G,t,5);first(X);
    for(u i=1;i<=F;i++)singles[i]=singles[i&(i-1)]|(1ULL<<(4*fst(i)));
    base=0;
    for(int i=0;i<n;i++)base|=(uw)cap[i]<<(4*i);
    hitx=F^A[bit(a)-1];
    h=allowance;r=budget;xx=e5;paid=0;
    qty[3]=n3;qty[4]=n4;qty[5]=n5;
    for(int k=3;k<=5;k++){qt[k]=0;lim[k]=-1;}
}
API int addrate(int j,int e,int count,uw *V,u *M,int *ys,int threshold){
    u t=bit(j)-1;
    b=j;Y=t;all=0;
    for(u i=0;i<=t;i++){all|=bit(i);down[i]=0;for(u d=0;d<=t;d++)if(!(d&i))down[i]|=bit(d);}
    leader=1;tol=threshold;
    if(tol>h)tol=h;
    if(threshold<0)tol=20;
    for(int i=0;i<count;i++){
        if(ABOVE(V[i],base))continue;
        u miss=M[i];
        state *Q=qlist[j];
        int go=1;
        for(int k=0;k<qt[j];k++)if(!Q[k].p && Q[k].e<=e && !(miss&~Q[k].miss) && !ABOVE(Q[k].room,V[i])){go=0;break;}
        if(!go)continue;
        size=0;
        int ok=run(ys+i*b);
        int p=threshold<0? (ok && upper<99 ? 0:99) : min2(threshold+1,ok?upper:99);
        for(u k=0;k<size;k++)found[list[k]]=0;
        if(p<=h && accept(V[i],miss,p,j,e)<0)return -1;
    }
    lim[j]=e;
    return qt[j];
}
static int low[11][32][32],steps[11],horizon;
static u *needB;static int cntB,rcount;
static uw nodes;
static int solve(int i,int start,int p,uw residual,u seen,u multi,int budget,int budget5){
    nodes++;
    if(low[i][budget][budget5]>p)return 0;
    if(i==horizon||steps[i]==5){
        int ok=0;
        for(int j=0;j<cntB;j++){
            u v=needB[j]&~multi;
            if(!ABOVE(singles[v],residual) && pc(v)<=budget){ok=1;break;}
        }
        if(!ok)return 0;
        if(i==horizon)return 1;
    }
    int t=steps[i],q=qt[t],end=lim[t]+1;
    state *Q=qlist[t];
    for(int k=start;k<=q;k++){
        int used=k==q?end:Q[k].e,y=budget-used,b5=budget5-(t==5?used:0);
        if(y<0||b5<0)continue;
        int v=k==q?p:p-Q[k].p;
        if(v<low[i+1][y][b5])continue;
        uw fee=k==q?0:Q[k].room;
        if(ABOVE(fee,residual))continue;
        u mask=k==q?(t==5?0:F):Q[k].miss;
        if(solve(i+1,steps[i+1]==t?k:0,v,residual-fee,seen|mask,multi|(mask&seen),y,b5))return 1;
    }
    return 0;
}
API int plan385(int nb,u *masks,int want3,int want4){
    if(r<0||r>=32||xx<0||xx>=32||h<0)return -1;
    nodes=0;cntB=nb;needB=masks;horizon=0;
    int z[3]={4,3,5};
    if(qt[4]>qt[3]){z[0]=3;z[1]=4;}
    for(int i=0;i<3;i++){
        int t=z[i];
        if((t==3&&!want3)||(t==4&&!want4))continue;
        for(int j=0;j<qty[t];j++)steps[horizon++]=t;
        for(int e=0;e<=r;e++)minprice[t][e]=(e==lim[t]+1)?0:99;
        for(int k=0;k<qt[t];k++){
            state a=qlist[t][k];minprice[t][a.e]=min2(minprice[t][a.e],a.p);
        }
    }
    steps[horizon]=0;
    for(int i=horizon;i>=0;i--)for(int b=0;b<=r;b++)for(int f=0;f<=xx;f++){
        int best=99;
        if(i==horizon)best=0;
        else{
            int t=steps[i];
            for(int e=0;e<=b && (t!=5||e<=f);e++){
                int value=minprice[t][e]+low[i+1][b-e][f-(t==5?e:0)];
                best=min2(value,best);
            }
        }
        low[i][b][f]=best;
    }
    return solve(0,0,h,base,horizon+paid<8?F:hitx,horizon+paid<7?F:horizon+paid==7?hitx:0,r,xx);
}
API uw node_count(void){return nodes;}

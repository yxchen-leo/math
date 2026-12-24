/* extended pair program. Build in the same directory as verify67pair.c */
/* Pair test on two replacement groups. */
typedef unsigned int u;
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
#define bit(x) (1u<<(x))
static inline int pc(u a){return __builtin_popcount(a);}
static inline u fst(u a){return __builtin_ctz(a);}
static int m,a,b;static int ignores;
static u F,g[16],alpha[1<<14],down[32],A[32],B[32],x[5],y[5],Y,good[32],all,okbit;
static int tol,surplus,upper;
static u opts[5][32],cnt[5],hit[32],room[5],w[5];
static u leader, found[1<<15],list[1<<15],size;
API int setup(int n,int *G,int k,int t){
    if(n>13 || k>5 || t>5 || k<1 || t<1)return -1;
    F=bit(n)-1;m=n;a=k;b=t;
    for(int i=0;i<m;i++)g[i]=G[i];
    for(u s=1;s<=F;s++){
        u r=s&(s-1);
        u t=alpha[r&~g[fst(s)]]+1;
        alpha[s]=t>alpha[r]?t:alpha[r];
    }
    Y=bit(b)-1;all=0;
    for(u j=0;j<=Y;j++){
        down[j]=0;
        for(u k=0;k<=Y;k++)if(!(j&k))down[j]|=bit(k);
        all|=bit(j);
    }
    return 0;
}
API int first(int *X){
    for(int i=0;i<a;i++)x[i]=X[i];
    for(u k=1;k<bit(a);k++)A[k]=A[k&(k-1)]|x[fst(k)];
    return 0;
}
static int allowed(u i){
    u ok=all;
    for(u j=Y;j;j--){
        if((int)alpha[F&~(A[i]|B[j])]+pc(i)+pc(j)>6)ok&=~down[j];
    }
    return ok;
}
static void walk(int i,int used,u code){
    if(i==a){
        if(!found[code]){found[code]=1;list[size++]=code;}
        if(used<upper)upper=used;
        return;
    }
    u mask=bit(i);
    for(u t=0;t<cnt[i];t++){
        u z=opts[i][t];int v=pc(z);if(v)v--;if(ignores>>i&1)v=0;
        if(used+v>tol||(leader && used+v>=upper))continue;
        int ok=1;
        for(u j=z;j;j&=j-1)if(!room[fst(j)]){ok=0;break;}
        if(!ok)continue;
        for(u j=0;j<mask;j++){
            hit[mask|j]=hit[j]|z;
            if(!(good[mask|j]&bit(hit[mask|j]))){ok=0;break;}
        }
        if(!ok)continue;
        for(u j=z;j;j&=j-1)room[fst(j)]--;
        walk(i+1,used+v,code|((u)v<<(3*i)));
        for(u j=z;j;j&=j-1)room[fst(j)]++;
        if(leader && !upper)return;
    }
}
static int run(int *Z){
    for(u j=0;j<(u)b;j++){
        y[j]=Z[j];
        if(pc(y[j])>5)return 0;
        room[j]=5-pc(y[j]);
    }
    for(u k=1;k<=Y;k++)B[k]=B[k&(k-1)]|y[fst(k)];
    for(int i=0;i<a;i++){
        u k=bit(i),q=good[k]=allowed(k);cnt[i]=0;
        for(int c=0;c<=5;c++){
            if((!(ignores>>i&1)&&c>tol+1) || pc(x[i])+c>5)continue;
            for(u h=q;h;h&=h-1){
                u z=fst(h);
                if(!(x[i]&B[z])&&pc(z)==c)opts[i][cnt[i]++]=z;
            }
        }
        if(!cnt[i])return 0;
    }
    for(u s=1;s<bit(a);s++)if(s&(s-1)){
        good[s]=allowed(s);
        if(!good[s])return 0;
    }
    upper=99;walk(0,0,0);return 1;
}
API int costs_ys(int count,int *Ys,int ceiling,int *out){
    leader=1;tol=ceiling;
    for(int i=0;i<count;i++){
        size=0;
        int ok=run(Ys+i*b);
        out[i]=ok?upper:99;
        for(u j=0;j<size;j++)found[list[j]]=0;
    }
    return 0;
}
API int loads(int *Z,int ceiling,int *out){
    leader=0;tol=ceiling;size=0;
    run(Z);
    for(u j=0;j<size;j++){found[list[j]]=0;out[j]=list[j];}
    return (int)size;
}

API void omit(int x){ignores=x;}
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
static int qty[6],h,r,xx;
static u hitx;
API void prepare385(int n,int *G,int t,int *X,int *cap,int n3,int n4,int n5,int budget,int e5,int allowance){
    setup(n,G,t,5);first(X);
    for(u i=1;i<=F;i++)singles[i]=singles[i&(i-1)]|(1ULL<<(4*fst(i)));
    base=0;
    for(int i=0;i<n;i++)base|=(uw)cap[i]<<(4*i);
    hitx=F^A[bit(a)-1];
    h=allowance;r=budget;xx=e5;
    qty[3]=n3;qty[4]=n4;qty[5]=n5;
    for(int k=3;k<=5;k++){qt[k]=0;lim[k]=-1;}
}
API int addrate(int j,int e,int count,uw *V,u *M,int *ys,int threshold){
    u t=bit(j)-1;
    b=j;Y=t;all=0;
    for(u i=0;i<=t;i++){all|=bit(i);down[i]=0;for(u d=0;d<=t;d++)if(!(d&i))down[i]|=bit(d);}
    leader=1;tol=threshold;
    if(tol>h)tol=h;
    for(int i=0;i<count;i++){
        if(ABOVE(V[i],base))continue;
        u miss=M[i];
        state *Q=qlist[j];
        int go=1;
        for(int k=0;k<qt[j];k++)if(!Q[k].p && Q[k].e<=e && !(miss&~Q[k].miss) && !ABOVE(Q[k].room,V[i])){go=0;break;}
        if(!go)continue;
        size=0;
        int ok=run(ys+i*b);
        int p=min2(threshold+1,ok?upper:99);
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
    return solve(0,0,h,base,horizon<8?F:hitx,horizon<7?F:horizon==7?hitx:0,r,xx);
}
API uw node_count(void){return nodes;}

/* Local experiment with graphs on exactly 67 points.  Count independent
   14-sets containing specified endpoints, updating pair multiplicities. */
typedef unsigned long long u64;
typedef unsigned __int128 set;
typedef unsigned int u32;
#define EXPORT __declspec(dllexport)
#define N 67
#define ALL ((((set)1)<<67)-1)
#define bit(v) (((set)1)<<(v))
static set G[N];
static int pairs[N][N];
static int visited[16];
static int nr,delta;
static inline int pop(set x){return __builtin_popcountll((u64)x)+__builtin_popcountll((u64)(x>>64));}
static inline int low(set x){return (u64)x?__builtin_ctzll((u64)x):64+__builtin_ctzll((u64)(x>>64));}
static inline void put(int j,int k,int m){pairs[j][k]+=m;pairs[k][j]+=m;}
static inline void emit(int p){
    nr++;
    if(!delta)return;
    visited[13]=p;
    for(int k=1;k<14;k++) for(int j=0;j<k;j++) put(visited[j],visited[k],delta);
}
static void rec(set X,int k){
    while(pop(X)>=k){
        if(k==1){
            if(!delta){nr+=pop(X);return;}
            while(X){int i=low(X);X&=X-1;emit(i);}
            return;
        }
        if(pop(X)<2*k && k>=3){
            set s=X;
            int room=pop(X)-k;
            while(s){
                int i=low(s);s&=s-1;
                set e=s&G[i];
                if(e){
                    if(--room<0)return;
                    s&=~(e&(-e));
                }
            }
        }
        int i=low(X);X&=X-1;
        visited[14-k]=i;
        rec(X&~G[i],k-1);
    }
}
static int extra(int i,int j,int inc){
    nr=0;delta=inc;
    visited[0]=i;visited[1]=j;
    rec(ALL&~(G[i]|G[j]|bit(i)|bit(j)),12);
    return nr;
}
EXPORT int loadgraph(u64* data){
    for(int i=0;i<N;i++){
        G[i]=data[2*i]|(set)data[2*i+1]<<64;
        for(int j=0;j<N;j++)pairs[i][j]=0;
    }
    nr=0;delta=1;rec(ALL,14);
    return nr;
}
EXPORT int more(int i,int j){return extra(i,j,0);}
EXPORT int paircount(int i,int j){return pairs[i][j];}
EXPORT int triangle(int i,int j){return pop(G[i]&G[j]);}
EXPORT int measure(int m){
    int w=0;
    for(int r=0;r<m;r++)for(int i=1;i<N;i++)for(int j=0;j<i;j++)if(G[i]&bit(j))w+=extra(i,j,0);
    return w;
}


static u64 zrand;
static unsigned xrand(void){
    zrand^=zrand<<13;zrand^=zrand>>7;zrand^=zrand<<17;return (unsigned)(zrand>>16);
}
static int nind,nt,edges,itnum;
static int tab[N][N];
static int add(int i,int j){
    int a=pairs[i][j];
    if(a && a!=extra(i,j,-1))return -1;
    nt+=pop(G[i]&G[j]);nind-=a;edges++;
    G[i]|=bit(j);G[j]|=bit(i);
    return a;
}
static int drop(int i,int j){
    int a=extra(i,j,1);
    nt-=pop(G[i]&G[j]);nind+=a;edges--;
    G[i]&=~bit(j);G[j]&=~bit(i);
    return a;
}
static set champion[N];
static int best,besttri,be;
static int cooldown,weight;
static void record(void){
    best=nind;besttri=nt;be=edges;
    for(int i=0;i<N;i++)champion[i]=G[i];
}
EXPORT int begin_search(u64*data,u64 seed,int penalty){
    zrand=seed*4164903690ULL+65498731512371ULL;
    nind=loadgraph(data);nt=0;edges=0;itnum=0;
    for(int i=0;i<N;i++)for(int j=0;j<i;j++){
        tab[i][j]=tab[j][i]=0;
        if(G[i]&bit(j)){nt+=pop(G[i]&G[j]);edges++;}
    }
    nt/=3;
    weight=penalty;cooldown=0;
    record();return nind;
}
static inline int jig(int n){return ((int)(xrand()%(n+1))-(int)(xrand()%(n+1)));}
static int choose(int w,int noise,int tenure,int fuss){
    int i0=-1,j0=-1,score=-2147000000;
    int randn=(int)(xrand()%256);
    int forced=nt && (randn<fuss||nt>9);
    for(int i=1;i<N;i++)for(int j=0;j<i;j++){
        int tr=pop(G[i]&G[j]);
        if(G[i]&bit(j)){
            if(!tr)continue;
            if(tab[i][j]>itnum && !forced)continue;
            int a=extra(i,j,0);
            int s=w*tr-a+jig(noise);
            if(s>score)i0=i,j0=j,score=s;
        } else if(!forced){
            int a=pairs[i][j];
            if((!a && tr)||tr>5)continue;
            if(tab[i][j]>itnum && (nt+tr||nind-a>=best))continue;
            int s=a-w*tr+jig(noise);
            if(s>score)i0=i,j0=j,score=s;
        }
    }
    if(i0<0)return 0;
    if(G[i0]&bit(j0))drop(i0,j0);
    else if(add(i0,j0)<0)return -1;
    tab[i0][j0]=tab[j0][i0]=itnum+2+xrand()%tenure;
    return 1;
}
EXPORT int iterate(int count,int penalty,int noise,int tenure,int fuss){
    for(int k=0;k<count;k++){
        if(!nt && !nind)return 0;
        itnum++;
        int w=weight;
        if(w<5)w=5;
        if(w>5000)w=5000;
        if(choose(w,noise,tenure,fuss)<0)return -1;
        if(nt<besttri || (nt==besttri && nind<best))record();
        if(nt<1)weight-=weight/25+1;
        if(nt>1)weight+=weight/20+1;
        if(weight<penalty/3)weight=penalty/3;
        if(weight>penalty*3)weight=penalty*3;
    }
    return best+besttri*100000;
}
EXPORT int getgraph(u64 *data,int* info,int cb){
    for(int i=0;i<N;i++){
        set x=cb?champion[i]:G[i];data[2*i]=(u64)x;data[2*i+1]=(u64)(x>>64);
    }
    info[0]=nind;info[1]=nt;info[2]=edges;info[3]=best;info[4]=besttri;info[5]=be;info[6]=itnum;info[7]=weight;
    return 0;
}


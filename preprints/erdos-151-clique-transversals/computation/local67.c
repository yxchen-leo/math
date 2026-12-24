/* Exploration, keeping only bounded-degree local patterns. */
typedef unsigned int u;
typedef unsigned long long word;
#define API __declspec(dllexport)
#define b(x) (1U<<(x))
static int n,t,k;
static u full;
static u g[15],dg[15],w[15],low[15],need[15],protect[15][15];
static u core_edges[110][2],ne;
static u pairs_[15][15], countpair[15];
static u elig[15][15][15]; // not used
static u odd_masks[16384];
static u guards[5][256][65]; // row: number of (y,z), list of packed y,z and flags
static int rows[5];
static u ng[15][15];
static word counters[12],*store;
static int length,limit;
static inline u pc(u x){return __builtin_popcount(x);}
static inline u fst(u x){return __builtin_ctz(x);}
static u lower[15];
static u cleared(u removed,u targets,int missing){
    u have=removed;
    u cand=full&~(have|targets);
    while(cand){
        u more=0;
        for(u z=cand;z;z&=z-1){
            u i=fst(z);
            if(missing? (pc(g[i]&have)>=w[i]) : (pc(g[i]&have)>w[i]-(dg[i]<=w[i]+1)))more|=b(i);
        }
        if(!more)break;
        have|=more;cand^=more;
    }
    return have;
}
static int check_obligatory(void){
    for(u j=0;j<ne;j++){
        u x=core_edges[j][0],y=core_edges[j][1];
        u gone=cleared(0,b(x)|b(y),1);
        int a=6+w[x]-pc(g[x]&gone),c=6+w[y]-pc(g[y]&gone);
        if(a+c<10 && (a<5||c<5))return 0;
    }
    return 1;
}
static u odd(u mask){
    if(odd_masks[mask]!=~0U)return odd_masks[mask];
    u unseen=mask,res=0;
    while(unseen){
        u black=unseen&-unseen,white=0,open=black;unseen^=black;
        int flag=0;
        while(open){
            u x=fst(open);open&=open-1;
            u ns=g[x]&mask;
            if((black&b(x)?black:white)&ns)flag=1;
            u v=ns&unseen;
            open|=v;unseen^=v;
            if(black&b(x))white|=v;else black|=v;
        }
        if(flag)res|=black|white;
    }
    return odd_masks[mask]=res;
}
static int qualifies(u x,u y,u z){
    if(protect[y][z]>1){
        u exclude=cleared(b(x),b(y)|b(z),0);
        protect[y][z]=(odd(full^exclude)>>y)&1;
    }
    return protect[y][z];
}
static int guardcheck(u x,u lows){
    u c=dg[x];
    for(u k=0;k<c;k++){
        u y=ng[x][k];
        for(u j=0;j<c;j++)protect[y][ng[x][j]]=2;
    }
    for(int a=0;a<rows[c];a++){
        u *rule=guards[c][a];
        u required=rule[0];
        int ok=1;
        for(u m=required;m;m&=m-1)if(lows&b(ng[x][fst(m)])){ok=0;break;}
        if(!ok)continue;
        for(u z=2;z<2+rule[1];z++){
            u Y=rule[z];
            if(!qualifies(x,ng[x][Y>>4],ng[x][Y&15])){ok=0;break;}
        }
        if(ok)return 1;
    }
    return 0;
}

static int seed(u roots,int x,int y){
    u open=full^roots,prior=0;
    while(open){
        u prev=open;
        for(u m=open;m;m&=m-1){
            u j=fst(m);
            if(pc(g[j]&prior)+(x==j)+(y==j)>need[j]){open^=b(j);prior|=b(j);}
        }
        if(open==prev)return 0;
    }
    return 1;
}
static int alive(void){
    u L=0,S=0;
    int cost=0;
    for(int i=0;i<n;i++){
        if(!w[i])L|=b(i);
        need[i]=w[i]-(dg[i]<=w[i]+1);
        if(need[i]>=dg[i])need[i]=dg[i]-1;
        if(dg[i]>=w[i]+2)S|=b(i);
        cost+=need[i]+1;
    }
    counters[0]++;
    if(!check_obligatory())return 0;
    counters[1]++;
    for(u j=L;j;j&=j-1){
        if(!guardcheck(fst(j),L))return 0;
    }
    counters[2]++;
    if(cost<=t/2){
        for(u m=S;m;m&=m-1){
            u x=fst(m);
            for(u v=g[x];v;v&=v-1){
                if(seed(b(x),fst(v),-1))return 0;
            }
        }
        counters[3]++;
        for(u m=S;m;m&=m-1){
            u x=fst(m);
            for(u p=m&~g[x]&~b(x);p;p&=p-1){
                u y=fst(p);
                for(u v=g[x];v;v&=v-1)for(u z=g[y];z;z&=z-1)
                    if(seed(b(x)|b(y),fst(v),fst(z)))return 0;
            }
        }
    }
    counters[4]++;
    return 1;
}
static void gen(int left,int i,word code){
    if(i==n){
        if(!left && alive()){
            if(length<limit)store[length]=code;
            length++;
        }
        return;
    }
    for(int j=0;j<=left&&j+lower[i]<=5;j++){
        w[i]=lower[i]+j;
        gen(left-j,i+1,code|((word)w[i]<<(3*i)));
    }
}
API void rules(int d,int cnt,int *data){
    int p=0;
    rows[d]=cnt;
    for(int i=0;i<cnt;i++){
        u *r=guards[d][i];
        r[0]=data[p++];r[1]=data[p++];
        for(int a=0;a<r[1];a++)r[2+a]=data[p++];
    }
}
API int process(int N,int K,int *L,int *F,word* stats,word* output,int cap){
    n=N;k=K;t=0;full=b(n)-1;
    for(int i=0;i<10;i++)counters[i]=0;
    ne=F[0];
    for(int i=0;i<ne;i++){
        core_edges[i][0]=F[1+2*i];core_edges[i][1]=F[2+2*i];
    }
    int rem=k;
    for(int i=0;i<n;i++){
        g[i]=L[i];dg[i]=pc(g[i]);t+=dg[i];
        lower[i]=dg[i]<=4?0:dg[i]-4;
        if(n<=10 && dg[i]+4==n)lower[i]++;
        rem-=lower[i];
        int p=0;
        for(u v=g[i];v;v&=v-1)ng[i][p++]=fst(v);
    }
    for(u i=0;i<=full;i++)odd_masks[i]=~0U;
    store=output;limit=cap;length=0;
    gen(rem,0,0);
    for(int i=0;i<10;i++)stats[i]=counters[i];
    return length;
}

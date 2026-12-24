/* Necessary local tests. Compiles with clang or gcc, with no headers. */
typedef unsigned int u;
typedef unsigned long long word;
#ifdef _WIN32
#define EXPORT __declspec(dllexport)
#else
#define EXPORT
#endif
#define bit(i) (1U<<(i))
static int n,weights[12],base[12],degree[12],req[12],spare[12];
static u g[12],all,low,roots;
static u tests[5][200][40];
static int testcount[5],count[8],capacity,depth,qualified;
static word *found;
static inline int pc(u w){return __builtin_popcount(w);}
static inline int fst(u w){return __builtin_ctz(w);}
static u odd[4096];
static int forbidden(int x,int y,int z){
    u gone=bit(x),prev;
    do{
        prev=gone;
        for(u t=all&~(gone|bit(y)|bit(z));t;t&=t-1){
            int a=fst(t);
            if(pc(g[a]&gone)>=weights[a]+1-(degree[a]<=weights[a]+1))gone|=bit(a);
        }
    }while(prev!=gone);
    if(odd[gone]==~0U){
        u rem=all^gone,result=0;
        while(rem){
            u next=rem&-rem,red=next,blue=0;
            rem^=next;
            int conflict=0;
            while(next){
                int i=fst(next);next&=next-1;
                u c=g[i]&rem;next|=c;rem^=c;
                if(red&bit(i)){blue|=c;if(red&g[i])conflict=1;}
                else{red|=c;if(blue&g[i])conflict=1;}
            }
            if(conflict)result|=red|blue;
        }
        odd[gone]=result;
    }
    return !(odd[gone]&bit(y));
}
static int guards(int x){
    int d=degree[x];
    u neigh[4],b=0;
    for(u t=g[x];t;t&=t-1)neigh[b++]=fst(t);
    u bad[4]={0},seen[4]={0};
    for(int a=0;a<testcount[d];a++){
        u *row=tests[d][a];int ok=1;
        for(u s=row[0];s;s&=s-1)if(low&bit(neigh[fst(s)])){ok=0;break;}
        if(!ok)continue;
        for(u j=2;j<2+row[1];j++){
            int y=row[j]/4,z=row[j]%4;
            if(!(seen[y]&bit(z))){
                seen[y]|=bit(z);
                if(forbidden(x,neigh[y],neigh[z]))bad[y]|=bit(z);
            }
            if(bad[y]&bit(z)){ok=0;break;}
        }
        if(ok)return 1;
    }
    return 0;
}
/* A seed must be independent of previous seeds. It pays for exactly
   one neighbor by reducing the required number of deleted neighbors. */
static int peel(u S){
    u gone=0,old;
    do{
        old=gone;
        for(u t=all&~(S|gone);t;t&=t-1){
            int i=fst(t);
            if(pc(g[i]&gone)>=req[i])gone|=bit(i);
        }
    }while(gone!=old);
    return (S|gone)==all;
}
static int choose(u S,u pool,int k,int slack){
    for(u t=pool;t;t&=t-1){
        int x=fst(t);
        if(spare[x]>slack)continue;
        for(u p=g[x];p;p&=p-1){
            int y=fst(p);
            req[y]--;
            int ok=k==1?peel(S|bit(x)):choose(S|bit(x),(t&(t-1))&~g[x],k-1,slack-spare[x]);
            req[y]++;
            if(ok)return 1;
        }
    }
    return 0;
}
static void evaluate(word code){
    count[0]++;
    int num=0,slack=0;
    low=roots=0;
    for(int i=0;i<n;i++){
        int d=degree[i],w=weights[i];
        if(!w)low|=bit(i);
        if(w<=2&&w+d>=4)num++;
        if(d>=w+2)roots|=bit(i);
        req[i]=w+1-(d<=w+1);
        if(req[i]>d)req[i]=d;
        spare[i]=d-1-req[i];
        slack+=d-2*req[i];
    }
    if(num<qualified)return;
    count[1]++;
    for(u t=low;t;t&=t-1)if(!guards(fst(t)))return;
    count[2]++;
    for(int k=1;k<=depth;k++){
        if(slack>=0&&choose(0,roots,k,slack/2))return;
        count[2+k]++;
    }
    if(count[7]<capacity)found[count[7]]=code;
    count[7]++;
}
static void allocate(int i,int left,word code){
    if(i==n){
        if(!left)evaluate(code);
        return;
    }
    for(int z=0;z<=left&&base[i]+z<=5;z++){
        weights[i]=base[i]+z;
        allocate(i+1,left-z,code|((word)weights[i]<<(3*i)));
    }
}
EXPORT int guarddata(int d,int rows,int *data){
    if(d<2||d>4||rows<0||rows>200)return -1;
    testcount[d]=rows;
    for(int i=0;i<rows;i++){
        u *r=tests[d][i];
        r[0]=*data++;r[1]=*data++;
        if(r[1]>38)return -1;
        for(u j=2;j<2+r[1];j++)r[j]=*data++;
    }
    return 0;
}
EXPORT int filter(int size,int *graph,int K,int mincount,int deep,int *stats,word* result,int cap){
    if(size<8||size>11||deep>4)return -1;
    n=size;all=bit(n)-1;
    for(int i=0;i<8;i++)count[i]=0;
    for(u i=0;i<=all;i++)odd[i]=~0U;
    for(int i=0;i<n;i++){
        g[i]=graph[i];degree[i]=pc(g[i]);
        if(degree[i]<2)return -1;
        base[i]=degree[i]>4?degree[i]-4:0;
        K-=base[i];
    }
    depth=deep;qualified=mincount;found=result;capacity=cap;
    allocate(0,K,0);
    for(int i=0;i<8;i++)stats[i]=count[i];
    return count[7];
}

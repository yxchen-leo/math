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
static int m,a,b;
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
static u omitted[5];
API int omit(int i,int m){for(int j=0;j<5;j++)omitted[j]=(i==j?(u)m:0);return 0;}
API int first(int *X){
    for(int i=0;i<a;i++)x[i]=X[i];
    for(u k=1;k<bit(a);k++)A[k]=A[k&(k-1)]|x[fst(k)]|omitted[fst(k)];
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
        u z=opts[i][t];int v=pc(z);if(v)v--;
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
            if(c>tol+1 || pc(x[i])+c>5)continue;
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

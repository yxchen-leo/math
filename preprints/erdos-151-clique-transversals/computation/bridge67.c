/* A local extension test on the graph induced by the neighbors of v.
   Entries are binary colorings of the live edges in lexicographic order.
   Supports 11 vertices, 20 edges, optionally exact projection rules. */
typedef unsigned int u;
typedef unsigned char byte;
typedef unsigned short half;
#define API __declspec(dllexport)
#define b(i) (1U<<(i))
#define SPACE (1<<24)
static u n,g[12],lim,edges,loc[4096],len[4096],w[12],N[12],end;
static u touch[4096][12],inc[4096][12],whol[4096],lit[12][12];
static u special[12],rule[12][32],active[4096],changed[4096],used;
static half lut[8192][65536]; // reserve address space, touched only on demand
static byte coloring[SPACE],B[1<<20];
static u xset[4096],prefer[12];
static inline int pc(u x){return __builtin_popcount(x);}
static inline int low(u x){return __builtin_ctz(x);}
static inline u pdep(u val,u mask){return __builtin_ia32_pdep_si(val,mask);}
static inline u pext(u val,u mask){return __builtin_ia32_pext_si(val,mask);}
API int table(int i,int d,int cnt,int *packets){
    if(i<=0||i>=8192||d>4)return -1;
    u sz=b(b(d));half *r=lut[i];
    for(u j=0;j<sz;j++)r[j]=0;
    for(int k=0;k<cnt;k++){
        u p=packets[k];if(p>=sz||!p)return -2;
        r[p]=p;
    }
    for(u a=0;a<b(d);a++)for(u j=0;j<sz;j++)if(j&b(a))r[j]|=r[j^b(a)];
    return 0;
}
API int init(int count,int *graph,byte *bad){
    n=count;lim=b(n);if(n>11||n<3)return -1;
    edges=0;
    for(u i=0;i<n;i++){
        g[i]=graph[i];N[i]=pc(g[i]);
        for(u s=g[i]&~(b(i)-1);s;s&=s-1){
            u j=low(s);if(j<=i)return -2;
            lit[i][j]=lit[j][i]=b(edges++);
        }
    }
    if(edges>20)return -3;
    end=0;
    for(u s=0;s<lim;s++){
        u E=0;
        for(u p=(lim-1)^s;p;p&=p-1){
            u x=low(p);
            for(u q=g[x]&~s;q;q&=q-1)E|=lit[x][low(q)];
        }
        whol[s]=E;loc[s]=end;len[s]=b(pc(E));end+=len[s];
        if(end>SPACE)return -4;
        for(u p=(lim-1)^s;p;p&=p-1){
            u x=low(p),mask=0;
            for(u q=g[x]&~s;q;q&=q-1)mask|=lit[x][low(q)];
            touch[s][x]=pext(mask,E);
            inc[s][x]=pext(g[x]&~s,g[x]);
        }
    }
    for(u i=0;i<len[0];i++)B[i]=(bad[i>>3]>>(i&7))&1;
    return end;
}
static int project(u s,u x,int narrow,int rev){
    u t=s|b(x),lost=pc(s&g[x]),M=touch[s][x],R=(len[s]-1)^M;
    int d=7+(int)w[x]-(int)lost,k=pc(M);
    int can=d<=7||special[x];
    u z=0;
    if(narrow && N[x]<=5 && k<=4)z=rule[x][inc[s][x]];
    if(!can && !z && (!rev || !active[t]))return 1;
    byte* a=coloring+loc[s];byte* h=coloring+loc[t];
    int newone=0,update=0,shrink=0;
    int height=b(k);
    u cols[256];if(height>256)return -1;
    for(int j=0;j<height;j++)cols[j]=pdep(j,M);
    int amb=(k>0&&(d<=4||(d<=6&&k>=2&&d-k<=3)));
    int eq=(k==2&&d==6);
    half *r=lut[z];
    int redo=rev&&active[t];
    int virgin=can&&!active[t];
    for(u i=0;i<len[t];i++){
        u base=pdep(i,R);
        if(redo&&!h[i]){
            for(int j=0;j<height;j++){
                byte *a0=&a[base|cols[j]];
                shrink|=*a0;*a0=0;
            }
            continue;
        }
        if(!virgin&&!redo&&can&&!h[i]&&!z)continue;
        u q=0;
        if(z){
            for(int j=0;j<height;j++)q|=((u)a[base|cols[j]])<<j;
            u v=r[q];
            for(u del=q^v;del;del&=del-1)a[base|cols[low(del)]]=0;
            shrink|=v!=q;q=!!v;
        }else if(eq){
            q=a[base]|a[base|cols[3]]|(a[base|cols[1]]&a[base|cols[2]]);
        }else if(amb){
            int sum=0;
            for(int j=0;j<height;j++)sum+=a[base|cols[j]];
            q=sum>=2;
        }else{
            for(int j=0;j<height;j++)q|=a[base|cols[j]];
        }
        if(can){
            if(virgin)h[i]=q;
            else{
                update|=h[i]&!q;h[i]&=q;
            }
            newone|=h[i];
        }else newone|=q;
    }
    if(shrink)changed[s]=++used;
    if(can){
        if(virgin||update)changed[t]=++used;
        active[t]=1;
    }
    return !!newone;
}
API int filter(int *vals,int *modes,int passes,int limit){
    for(u s=0;s<lim;s++)active[s]=changed[s]=0;
    for(u i=0;i<n;i++){
        w[i]=vals[i];
        special[i]=modes[32*i];for(u j=1;j<32;j++)rule[i][j]=modes[32*i+j];
    }
    for(u i=0;i<len[0];i++)coloring[i]=B[i];
    active[0]=changed[0]=used=1;
    u prev=0;
    for(int cycle=0;cycle<passes;cycle++){
        u start=used;
        for(u si=0;si<lim;si++){
            u s=(cycle&1)?(lim-1)^si:si;
            if(!active[s]||pc(s)>=limit)continue;
            for(u a=(lim-1)^s;a;a&=a-1){
                u x=low(a);
                if(!(g[x]&~s))continue;
                u t=s|b(x);
                if(changed[s]<=prev&&changed[t]<=prev)continue;
                int b0=project(s,x,1,cycle>0);
                if(b0<0)return -1;
                if(!b0)return 0;
            }
        }
        if(used==start)break;
        prev=start;
    }
    int c=0;
    for(u i=0;i<len[0];i++)c+=coloring[i];
    return c;
}


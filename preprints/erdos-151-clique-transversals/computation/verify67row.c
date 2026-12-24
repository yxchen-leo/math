/* Row inequalities for nine-vertex neighborhoods. */
typedef unsigned int u;
typedef unsigned long long w;
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
#define bit(j) (1u<<(j))
#define block 0x8888888888888888ULL
static inline int pc(u a){return __builtin_popcount(a);}
static inline int first(u a){return __builtin_ctz(a);}
static int m;
static u F,g[16],alpha[16384],idx[16384],size[16384],target;
static w one[16384],room;
static int cap,n;
static w *costlist;static u *misslist,*detail;
static u forbid[32],col[6];
static int dom,nopt,low;
static w steps;
static int overflow;
API int prepare(int nr,int *G,int *limit){
    if(nr<1||nr>13)return -1;
    m=nr;F=bit(m)-1;nopt=0;room=0;
    for (int i=0;i<m;i++){g[i]=G[i];room|=(w)limit[i]<<(4*i);}
    for (u x=1;x<=F;x++){
        u r=x&(x-1),i=first(x);
        u t=alpha[r&~g[i]]+1;
        alpha[x]=t>alpha[r]?t:alpha[r];one[x]=one[r]|((w)1<<(4*i));
    }
    for(int j=4;j>=0;j--)for(u i=0;i<=F;i++)
        if(pc(i)==j&&alpha[i]==j&&alpha[F^i]<=4){
            idx[nopt]=i;size[nopt++]=j;
        }
    return nopt;
}
/* Signed nibble tests. All individual costs and limits are at most four. */
static inline int better(w x,u m,w y,u k){return !(k&~m)&&!((y-x)&block);}
static void store(w cost,u miss){
    if(dom){
        for(int i=0;i<n;i++)if(better(costlist[i],misslist[i],cost,miss))return;
        for(int i=0;i<n;){
            if(better(cost,miss,costlist[i],misslist[i])){
                costlist[i]=costlist[--n];misslist[i]=misslist[n];
            } else i++;
        }
    }
    if(n>=cap){overflow=1;return;}
    costlist[n]=cost;misslist[n]=miss;
    if(!dom)for(int i=0;i<target;i++)detail[n*target+i]=col[i];
    n++;
}
static void walk(int i,int start,u seen,u single,w cost,int max,int sum){
    steps++;
    int left=target-i;
    if(!left){store(cost,F^seen);return;}
    u b=bit(i);
    /* At most five single hits use five distinct columns. */
    if(target==5&&pc(single)+pc(F^seen)>max+i+left)return;
    if(dom&&(i>=3)){
        for(int q=0;q<n;q++)if(better(costlist[q],misslist[q],cost,F^seen))return;
    }
    for(int j=start;j<nopt;j++){
        u a=idx[j];
        if(sum+left*size[j]<low)break;
        int h=max-pc(seen&a);
        if(h<0)continue;
        w z=cost+one[seen&a];
        if((room-z)&block)continue;
        int ok=1;
        for(u t=b;t;){
            t--;u y=forbid[t]&~a;
            if(alpha[y]+pc(t)>4){ok=0;break;}
            forbid[b|t]=y;
        }
        if(!ok)continue;
        col[i]=a;
        walk(i+1,j,seen|a,(single&~a)|(a&~seen),z,h,sum+size[j]);
        if(overflow)return;
    }
}
API int columns(int t,int mx,int mode,int limit,w* costs,u* miss,u *out){
    dom=mode;target=t;cap=limit;costlist=costs;misslist=miss;detail=out;
    forbid[0]=F;steps=0;n=0;overflow=0;low=t==5?2*m-5:0;
    walk(0,0,0,0,0,mx,0);
    return overflow?-n:n;
}
API w numsteps(void){return steps;}


static u limpass,addr[6][10000];
static u countsg[6];
#define MAXT 10000
static w cc[6][MAXT];static u zm[6][MAXT],dem[6][MAXT];
static u B[8192],nb,pos[16],unit[16384];
static u numt[13],quota,left[14];
static unsigned char *poss;
static int seek;
static int bestscore;
/* Check the residual bit set for b full-size groups at each node. */
static int inn(int i,int p,u avail,w room,u off,u missed,u multi){
    steps++;
    if(!((poss[off>>3]>>(off&7))&1u))return 0;
    if(seek && (int)avail<=bestscore)return 0;
    if(i==quota){
        for(int h=0;h<nb;h++){
            u use=B[h]&~multi;
            int val=(int)avail-pc(use);
            if(val<=bestscore||((room-one[use])&block))continue;
            u t=off-unit[use];
            if(poss[t>>3]>>(t&7)&1){
                bestscore=val;
                if(!seek||!use)return !seek || val==limpass;
            }
        }
        return 0;
    }
    int t=numt[i];
    for(int j=p;j<countsg[t];j++){
        if(dem[t][j]+left[i+1]>avail)break;
        w x=cc[t][j];if((room-x)&block)continue;
        u z=zm[t][j];
        if(inn(i+1,numt[i+1]==t?j:0,avail-dem[t][j],room-x,off-addr[t][j],missed|z,multi|(missed&z)))return 1;
    }
    return 0;
}

API int plan(int count,u* nonraised,u *limits){
    if(count>8192)return -1;
    nb=count;u s=1;
    for(int i=0;i<m;i++){pos[i]=s;s*=1+limits[i];}
    for(u i=1;i<=F;i++)unit[i]=unit[i&(i-1)]+pos[first(i)];
    for(int i=0;i<nb;i++)B[i]=nonraised[i];
    return s;
}
API int addgroup(int t,int count,w *costs,u *masks){
    if(count>=MAXT)return -1;
    countsg[t]=count;
    for(int i=0;i<count;i++){
        cc[t][i]=costs[i];zm[t][i]=masks[i];u q=0,y=0;
        for(int j=0;j<m;j++){u v=(costs[i]>>(4*j))&15;q+=v*pos[j];y+=v;}
        addr[t][i]=q;dem[t][i]=y;
        if(i>0&&dem[t][i-1]>y)return -2;
    }
    return 0;
}
API int test(int n,u *groups,unsigned char* bits,int budget,int mode){
    quota=n;poss=bits;steps=0;seek=mode;bestscore=-1;
    left[n]=0;numt[n]=0;
    for(int i=n-1;i>=0;i--){
        numt[i]=groups[i];
        if(!countsg[groups[i]])return -1;
        left[i]=left[i+1]+dem[groups[i]][0];
    }
    u x=0;
    for(int i=0;i<m;i++)x+=pos[i]*((room>>(4*i))&15);
    if(budget<0||budget<(int)left[0])return -1;
    limpass=budget-left[0];
    inn(0,0,budget,room,x,0,0);
    return bestscore;
}


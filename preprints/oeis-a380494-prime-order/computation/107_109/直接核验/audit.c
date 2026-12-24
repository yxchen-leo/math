/* Independent interval verifier for A380494. Each interval starts at a
   checkpoint and is replayed up to the next checkpoint. Claimed end
   heights only prune tests for drivers which must never reach a label.
   Exceeding any claimed end height makes the run fail. */
typedef unsigned long long U;
typedef unsigned int I;
typedef unsigned char B;
#ifdef _WIN32
#define EX __declspec(dllexport)
#ifdef NOCRT
int __stdcall DllMainCRTStartup(void *m,I r,void *x){return 1;}
void *memset(void *p,int v,U n){for(U i=0;i<n;i++)((volatile B*)p)[i]=v;return p;}
#endif
#else
#define EX
#endif
enum { D=120, W=128, K=64*W };
#define LIMIT (1ULL<<43)
#define CHECK(p) do{if(!(p))return __LINE__;}while(0)
static U tape[D][K+1], *cursor[D], height[D], end[D], quota[D], scan[D];
static U skip[D][D][W];
static B sum[100000], step[D][D];
static I risks[K];
static int ready;
static void prepare(void){
    if(ready)return;
    for(I x=0;x<100000;x++){
        I s=0;
        for(I t=x;t;t/=10)s+=t%10;
        sum[x]=s;
    }
    for(I d=2;d<D;d++)for(I e=2;e<D;e++){
        I m=1;while((d*m)%e)m++;
        step[d][e]=m;
    }
    /* skip[m][r] keeps indices i with i != r (mod m). */
    for(I m=1;m<D;m++)for(I r=0;r<m;r++){
        for(I w=0;w<W;w++)skip[m][r][w]=~0ULL;
        for(I i=r;i<K;i+=m)skip[m][r][i/64]^=1ULL<<(i%64);
    }
    ready=1;
}
static I sum10(U x){return sum[x%10000]+sum[x/10000%10000]+sum[x/100000000];}

/* The d queue contains consecutive groups of K multipliers. All multiples
   covered already are removed. Each remaining item is tagged with every
   possible competitor, or with 127 to request a full membership test. */
static int fill(I d){
    U keep[W];
    U a=scan[d]+1, last=end[d]/d;
    CHECK(a<=last);
    U b=(a+K-1<last?a+K-1:last);
    I len=(I)(b-a+1), words=(len+63)/64;
    scan[d]=b;
    for(I w=0;w<words;w++)keep[w]=~0ULL;
    for(I i=0;i<len;i++)risks[i]=0;
    if(len%64)keep[words-1]=(1ULL<<(len%64))-1;
    U lo=a*d, hi=b*d;
    for(I e=2;e<D;e++){
        if(e==d || end[e]<lo)continue;
        I m=step[d][e], r=(I)((m-a%m)%m);
        if(height[e]>=hi){
            const U *mask=skip[m][r];
            for(I w=0;w<words;w++)keep[w]&=mask[w];
            continue;
        }
        U mx=hi<end[e]?hi:end[e];
        I through=(I)(mx/d-a);
        for(I i=r;i<=through;i+=m){
            if((a+i)*d<=height[e]){
                keep[i/64]&=~(1ULL<<(i%64));
            }else{
                I u=risks[i];
                risks[i]=u>=128?127:(u==127?127:(u<<7)|e);
            }
        }
    }
    U *p=tape[d];
    cursor[d]=p;
    for(I w=0;w<words;w++){
        U mask=keep[w];
        while(mask){
            I i=w*64+__builtin_ctzll(mask);
            U x=(a+i)*d;
            *p++=(x<<21)|((U)risks[i]<<7)|(1+sum10(x));
            mask&=mask-1;
        }
    }
    *p=0;
    return 0;
}
static int used(U x){
    for(I e=2;e<D;e++)if(height[e]>=x && x%e==0)return 1;
    return 0;
}
#ifdef AFTER107
#define TRIGGER(d) ((d)==109)
#else
#define TRIGGER(d) ((d)==107 || (d)==109)
#endif
#ifdef RECORD_FIRST
/* Optional output for prime_positions.py. One row per newly used driver. */
static U first_use[D][4];
EX void first_uses(U *out){
    for(I i=0;i<D;i++)for(I j=0;j<4;j++)out[4*i+j]=first_use[i][j];
}
#endif
/* Data layout: index, last value, next driver, last driver, 120 counts
   and 120 heights. Index 1 denotes the initial value 1. */
EX int replay(const U *from,const U *to,U *obs){
    prepare();
#ifdef RECORD_FIRST
    for(I i=0;i<D;i++)first_use[i][0]=0;
#endif
    CHECK(0<from[0] && from[0]<to[0] && from[1]<LIMIT && to[1]<LIMIT);
    CHECK(1+sum10(from[1])==from[2]);
    U total=0;
    for(I e=2;e<D;e++){
        U h=from[4+D+e],z=to[4+D+e];
        CHECK(h<=z && z<LIMIT && h%e==0 && z%e==0);
        CHECK(from[4+e]<=to[4+e]);
        height[e]=h;end[e]=z;scan[e]=h/e;
        quota[e]=to[4+e]-from[4+e];
        total+=quota[e];
        cursor[e]=tape[e];tape[e][0]=0;
    }
    CHECK(total==to[0]-from[0]);
    I d=(I)from[2],who=0;
    U last=0;
    for(U n=from[0];n<to[0];){
        CHECK(2<=d && d<D && !TRIGGER(d));
        U v=*cursor[d];
        if(!v){
            int ret=fill(d);if(ret)return ret;
            continue;
        }
        cursor[d]++;
        U x=v>>21;
        I e=(v>>7)&127, f=(v>>14)&127;
        if(e==127){if(used(x))continue;}
        else if(height[e]>=x || height[f]>=x)continue;
        CHECK(quota[d]>0);
        quota[d]--;
#ifdef RECORD_FIRST
        if(!height[d]){
            first_use[d][0]=n+1;
            first_use[d][1]=n==from[0]?from[1]:last;
            first_use[d][2]=n==from[0]?from[3]:who;
            first_use[d][3]=x;
        }
#endif
        /* fill limits every output to x<=end[d]. */
        height[d]=x;n++;last=x;who=d;d=v&127;
        if(TRIGGER(d))CHECK(n==to[0]);
    }
    obs[0]=last;obs[1]=d;obs[2]=who;
    CHECK(last==to[1] && d==to[2] && who==to[3]);
    for(I e=2;e<D;e++)CHECK(quota[e]==0 && height[e]==end[e]);
    return 0;
}

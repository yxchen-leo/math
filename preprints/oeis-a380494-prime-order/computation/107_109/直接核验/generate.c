/* Exact simulation of A380494. All driver caches use the same integer
   intervals. Only concurrently open intervals need live collision links. */
typedef unsigned int u32;
typedef unsigned long long u64;
typedef unsigned char u8;
#ifdef _WIN32
#define API __declspec(dllexport)
#ifdef NOCRT
int __stdcall DllMainCRTStartup(void *m,u32 r,void *x) { return 1; }
void *memset(void *p,int v,u64 n) { for(u64 i=0;i<n;i++) ((volatile u8*)p)[i]=v;return p; }
#endif
#else
#define API
#endif
#ifndef WIDTH
#define WIDTH 200000
#endif
enum {D=120, N=WIDTH, R=1000000/WIDTH, CAP=5*N+4*D, WORDS=CAP/64+4*D};
_Static_assert(1000000%N==0 && D>9*13+1,"width or driver limit");
static u8 digit[10000000];
static u64 pattern[D][2*D], bits[WORDS];
static u32 start[D+1],bs[D], pos[WORDS], elem[CAP], linkto[CAP];
static u32 *ptr[D];
static int block[D];
static u32 last[D],size[D],g[D][D];
static u64 calls[D],taken[D], stepno, lastx;
static u32 driver,source;
static u64 collisions, wasted, built;
static int fault;
#define ASSERT(c) do{ if(!(c)){fault=__LINE__;return;} }while(0)
static inline u32 gcd32(u32 a,u32 b){ while(b){u32 c=a%b;a=b;b=c;}return a; }
static inline u32 digitSum(u64 x){return digit[x/1000000]+digit[x%1000000];}
static inline u32 indexof(u32 d,u32 k){
    u32 w=bs[d]+(k>>6);u64 bit=1ULL<<(k&63);
    if(!(bits[w]&bit))return 0;
    return pos[w]+__builtin_popcountll(bits[w]&(bit-1));
}
/* Eliminate k=0 mod m from consecutive multiples indexed from first. */
static inline void clear_m(u64 *a,u32 words,u32 first,u32 m){
    u32 offset=(first% m);
    u64 mask=pattern[m][offset];
    if((64%m)==0){
        for(u32 i=0;i<words;i++)a[i]&=mask;
        return;
    }
    u32 i=0;
    if((m&1) && m>8){
        /* Find the start in the cyclic array of m 64-bit masks. */
        offset=(first*g[0][m])%m;
        const u64 *rep=pattern[m]+offset;
        for(;i+m<=words;i+=m)for(u32 j=0;j<m;j++)a[i+j]&=rep[j];
        for(u32 j=0;i<words;j++,i++)a[i]&=rep[j];
        return;
    }
    u32 jump=64%m;
    for(;i<words;i++) {
        a[i]&=pattern[m][offset];
        offset+=jump;
        if(offset>=m)offset-=m;
    }
}
static void refill(u32 d){
    u32 others[D],nOther=0;
    int b=++block[d];
    u64 low=(u64)b*N;
    ASSERT(low+N<=10000000000000ULL);
    u64 first64=(low+d-1)/d;
    u32 off=first64*d-low;
    u32 count=(N-off+d-1)/d, nw=(count+63)>>6;
    u64 *a=bits+bs[d];
    u64 bans[2]={0,0};
    for(u32 e=2;e<D;e++){
        if(block[e]>b){
            u32 f=g[d][e];bans[f>>6]|=1ULL<<(f&63);
        }else if(block[e]==b && e!=d)others[nOther++]=e;
    }
    u32 base=start[d],ix=base;
    ptr[d]=elem+base;
    if(!(bans[0]&2)){
        for(u32 i=0;i<nw;i++)a[i]=~0ULL;
        if(!low)*a&=~1ULL;
        if(count%64)a[nw-1]&=(1ULL<<(count%64))-1;
        for(u32 half=0;half!=2;half++){
            u64 ban=bans[half];
            while(ban){
                u32 m=64*half+__builtin_ctzll(ban);
                ban&=ban-1;
                clear_m(a,nw,(u32)(first64%m),m);
            }
        }
        u32 high=1+digit[b/R];
        const u8 *dig=digit+(b%R)*N;
        for(u32 w=0;w<nw;w++){
            u64 z=a[w];
            pos[bs[d]+w]=ix;
            while(z){
                u32 r=off+(64*w+__builtin_ctzll(z))*d;
                elem[ix++]=(r<<8)|(high+dig[r]);
                z&=z-1;
            }
        }
        for(u32 j=0;j<nOther;j++){
            u32 e=others[j];
            if(!size[e]){
                for(u32 k=(g[d][e]-first64%g[d][e])%g[d][e];k<count;k+=g[d][e]){
                    u32 i=indexof(d,k);
                    if(i) { ASSERT(!(elem[i]&128));elem[i]&=~255u; }
                }
                continue;
            }
            u32 f=g[d][e],q=g[e][d],k=(f-first64%f)%f;
            u32 l=(off+d*k)/e;
            u32 since=(u32)(ptr[e]-elem);
            for(;k<count;k+=f,l+=q){
                u32 i=indexof(d,k);
                if(!i)continue;
                u32 p=indexof(e,l);
                if (p<since || !(elem[p]&255)) {
                    ASSERT(!(elem[i]&128));
                    elem[i]&=~255u;
                } else {
                    ASSERT((elem[i]&~128u)==(elem[p]&~128u));
                    if(elem[i]&128)continue;
                    if(elem[p]&128)linkto[i]=linkto[p];else linkto[i]=p;
                    linkto[p]=i;
                    elem[p]|=128;elem[i]|=128;
                }
            }
        }
    }
    ASSERT(ix<start[d+1]);
    size[d]=ix-base;
    elem[ix]=0xffffffffu;
    calls[d]++;
    built+=size[d];
}
static void accepted(u32 d,u32 i){
    if(elem[i]&128){
        collisions++;
        u32 j=linkto[i],left=D;
        while(j!=i){
            ASSERT(j<CAP && (elem[j]&128) && --left);
            elem[j]&=~255u;
            j=linkto[j];
        }
    }
    (void)d;
}
API void reset63(void){
    for(u32 i=1;i<10000000;i++)digit[i]=digit[i/10]+i%10;
    u32 a=1,w=1;
    for(u32 d=2;d<D;d++){
        start[d]=a;bs[d]=w;
        block[d]=-1;size[d]=0;calls[d]=taken[d]=0;
        ptr[d]=elem+a;elem[a]=0xffffffffu;
        a+=N/d+3;w+=(N/d+64)/64+1;
        for(u32 e=2;e<D;e++)g[d][e]=e/gcd32(e,d);
        if((d&1)&&d>8)for(u32 i=1;i<d;i++)if(64*i%d==1)g[0][d]=i;
        for(u32 j=0;j<d;j++){
            u64 z=~0ULL;
            u32 shift=((d&1)&&d>8)?(64*j)%d:j;
            for(u32 k=(d-shift)%d;k<64;k+=d)z&=~(1ULL<<k);
            pattern[d][j]=pattern[d][j+d]=z;
        }
    }
    start[D]=a;
    driver=2;source=0;stepno=lastx=1;fault=0;
    built=wasted=collisions=0;
    ASSERT(a<CAP && w<WORDS);
}
/* Stop immediately on the first S=106 or S=108 if watch is true. */
API int advance63(u64 limit,int watch,u64 *trace){
    u32 d=driver, prev=source, x=0;
    u64 n=stepno;
    u64 saved=lastx;
    while(n<limit && !fault){
        u32 *p=ptr[d];
        u32 word=*p;
        if(__builtin_expect(word==0xffffffffu,0)){
            refill(d);continue;
        }
        ptr[d]=p+1;
        if(__builtin_expect(!(word&255),0)){
            wasted++;continue;
        }
        if(__builtin_expect(word&128,0))accepted(d,(u32)(p-elem));
        n++;
        prev=d;
        x=word>>8;
        taken[d]++;
        last[d]=x;
        d=word&127;
        if(trace)trace[n-stepno-1]=(u64)block[prev]*N+x;
        if(watch && (d==107 || d==109))break;
    }
    if(n>stepno)saved=(u64)block[prev]*N+x;
    source=prev;driver=d;lastx=saved;stepno=n;
    return fault;
}
API void info63(u64 *out){
    out[0]=stepno;out[1]=lastx;out[2]=driver;out[3]=source;
    out[4]=built;out[5]=collisions;out[6]=wasted;
    for(u32 d=2;d<D;d++){
        out[d+8]=taken[d];
        out[d+8+D]=block[d]<0?0:((u64)block[d]*N+last[d]);
        out[d+8+D*2]=calls[d];
        out[d+8+D*3]=block[d]<0?0:((u64)block[d]*N+
             ((*ptr[d]==0xffffffffu)?N:(*ptr[d]>>8)));
    }
}
API int restore63(const u64 *a){
    reset63();
    stepno=a[0];lastx=a[1];driver=a[2];source=a[3];
    if(driver<2||driver>=D||source>=D||lastx>=10000000000000ULL)return __LINE__;
    for(u32 d=2;d<D;d++){
        taken[d]=a[8+d];
        u64 x=a[8+D+d];
        if(x%d || x>=10000000000000ULL)return __LINE__;
        block[d]=(int)(x/N)-1;
        last[d]=x%N;
    }
    for(u32 d=2;d<D;d++)if(taken[d]){
        refill(d);
        if(fault)return fault;
        while(*ptr[d]!=0xffffffffu && (*ptr[d]>>8)<=last[d]){
            if(*ptr[d]&128)accepted(d,(u32)(ptr[d]-elem));
            ptr[d]++;
            if(fault)return fault;
        }
    }
    return fault;
}


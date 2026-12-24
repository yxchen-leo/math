/* A380494. Search for a two-place congruence for p,p+2.
   Input: 113 <= p <= 100000000, p mod 6 = 5.  No primality assumption
   is used here. The Python driver tests primality. Serial interface. */
#ifdef NOCRT
int __stdcall DllMainCRTStartup(void *m, unsigned r, void *x) {return 1;}
#define API __declspec(dllexport)
#else
#define API
#endif
typedef unsigned int u32;
typedef unsigned long long u64;
enum { SLOTS=16384, A_MAX=8 };
static u32 key[SLOTS], value[SLOTS], stamp[SLOTS], tick;

static u32 power10(u32 e,u32 d){
    u64 a=10,r=1;
    while (e){
        if(e&1) r=r*a%d;
        a=a*a%d;
        e>>=1;
    }
    return (u32)r;
}
static u32 inverse(u32 x,u32 d){
    long long a=x,b=d,u=1,v=0;
    while(b){
        long long q=a/b,r=a%b,w=u-q*v;
        a=b;b=r;u=v;v=w;
    }
    return a==1?(u32)((u%d+d)%d):0;
}
static u32 slot(u32 x){
    u32 i=(x*2654435761u)>>18;
    while(stamp[i]==tick && key[i]!=x) i=(i+1)&(SLOTS-1);
    return i;
}
/* 10^j=v mod d, 0<=j<=last. Entries are re-used only for identical d
   within one test. A modulus sharing a prime with 10 permits only j=0
   because here v equals -1 modulo each such prime. */
static int logarithm(u32 v,u32 d,int last,u32 step,u32 *inv){
    if(v==1)return 0;
    if(!v||d%2==0||d%5==0)return -1;
    if(!*inv){
        if(!++tick){
            for(int i=0;i<SLOTS;i++)stamp[i]=0;
            tick=1;
        }
        u32 w=1;
        for(u32 j=0;j<step;j++){
            u32 i=slot(w);
            if(stamp[i]==tick)break;
            key[i]=w;value[i]=j;stamp[i]=tick;
            w=w*10%d;
        }
        *inv=inverse(power10(step,d),d);
    }
    for(u32 k=0;k<=(u32)last;k+=step){
        u32 i=slot(v);
        if(stamp[i]==tick && k+value[i]<=(u32)last)return (int)(k+value[i]);
        v=(u32)((u64)v * (*inv) % d);
    }
    return -1;
}
/* plus one for a match, zero for a miss, minus one outside the radius */
static int check(int s,int d,int *out){
    int m=s/9, C=s%9+3, k=2*d-s;
    u64 b=363ull*s, z=50ull*C*(u64)((long long)k*k);
    if(z>2*b)return -1;
    u32 v=power10(m,d), y=((u64)C*v+d-1)%d, inv=0;
    u32 step=1;while(step*step<=(u32)m)step++;
    for(int a=0;a<=A_MAX && z<=2*b;a++,z*=10){
        u32 hi=a?power10(m-a,d):v;
        u32 target=(y+d-hi)%d;
        if(z<=b){
            int j=logarithm(target,d,m-a,step,&inv);
            if(j>=0){
                out[0]=d;out[1]=a;out[2]=j;
                return 1;
            }
        }else{
            /* If one high place is insufficient, both must be among
               the top 9 positions for this sufficient condition. */
            u64 t=1;
            for(int f=a;f<=A_MAX;f++,t*=10){
                if((z-b)*t>b)break;
                if(power10(m-f,d)==target){
                    out[0]=d;out[1]=a;out[2]=m-f;
                    return 1;
                }
            }
        }
    }
    return 0;
}
API int find_pair(int p,int *out){
    if(p<113||p>100000000||p%6!=5)return -1;
    int s=p-1,c=s/2,left=c-(c-1)%9,right=left+9;
    int moreL=1,moreR=1;
    while(moreL||moreR){
        if(moreL){
            int t=check(s,left,out);
            if(t>0)return 1;
            moreL=t>=0;left-=9;
        }
        if(moreR){
            int t=check(s,right,out);
            if(t>0)return 1;
            moreR=t>=0;right+=9;
        }
    }
    return 0;
}

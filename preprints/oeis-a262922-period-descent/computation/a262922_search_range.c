/* Integer state search for the long window.  All printed witnesses are
   intended for a second, much smaller verifier. Clang, no special libraries.
   Method 0: start at i=1 with eta=2^k or R+2^k. Method 1: start at
   i=-R-H with eta in [-6(H+7)+1,-1]. h is positive odd, h+8<=R. */
extern int printf(const char *,...);
extern int atoi(const char *);
extern int fflush(void *);
typedef unsigned int u32;
typedef long long i64;
typedef unsigned long long u64;
#define MAXST 32768
#define MASK 65535
static u32 cnt, keys[MASK+1],stamp[MASK+1],ep;
static u32 sx[2][MAXST], cost_max, maxcost;
static unsigned char st[2][MAXST];
static u64 cost;
static inline u32 gcd(u32 a,u32 b){
    if(b==1)return 1;
    while(b){u32 r=a%b;a=b;b=r;}
    return a;
}
static inline u32 two(u32 x){return x&(-x);}
static inline u32 mag(int i){return i<0?-i:i;}
static inline u32 odd(u32 x){return x?x/two(x):0;}
static u32 *out;
static unsigned char *masks;
static int neg;
static inline void add(int y,u32 b){
    if(!b||(neg && y>=0)||cnt==MAXST)return;
    u32 k=((u32)y*2654435761u) >> 16;
    while(stamp[k]==ep){
        if(out[keys[k]]==(u32)y){masks[keys[k]]|=b;return;}
        k=(k+1)&MASK;
    }
    stamp[k]=ep;
    keys[k]=cnt;
    masks[cnt]=b;
    out[cnt++]=y;
}
static void begin(u32 lane,int n){
    if(!++ep){for(int j=0;j<=MASK;++j)stamp[j]=0;++ep;}
    out=sx[lane];masks=st[lane];
    neg=n;cnt=0;
}
__declspec(dllexport) int solve(int r,int h,int H,int depth,u32 limit,u32 *used){
    begin(0,0);
    int orig=H<0?1:-r-H;
    if(H<0){
        for(int z=1;z<=6*r+15;z*=2){add(z,3);add(z+r,3);}
    }else{
        for(int z=1;z<6*(H+7);z++)add(-z,3);
    }
    *used=0;
    for(int j=0;j<depth;++j){
        int i=orig+j;
        if(cnt>=MAXST || *used>limit)return -1;
        u32 n=cnt;*used+=n;
        u32 *ary=sx[j&1];
        unsigned char *p=st[j&1];
        begin((j+1)&1,i+1<=-r);
        u32 v=i==h ? (1u<<30) : two(mag(i-h));
        u32 m=odd(mag(i));
        for(u32 u=0;u<n;++u){
            int y=(int)ary[u];
            if(!y && !i)continue; /* would be a reset */
            u32 g=m?gcd(mag(y),m):odd(mag(y));
            int z=y/(int)g;
            u32 b=(v==1?p[u]:(p[u]&2));
            if(b){
                if(g==1) {
                    if(((i+r+1)&1))b=((b&1)<<1)|(b>>1);
                    if((i64)y+i+r>=1000000000)return -1;
                    add(y+i+r,b);
                }else add(z,b);
            }
            if(v!=1 && p[u]&1){
                if(!y){add(0,3);continue;}
                for(u32 q=2;q<=v && !(z&1);q*=2){
                    z/=2;add(z,q==v?3:2);
                }
            }
        }
        if(!cnt)return j+1;
    }
    return -1;
}
static int seek(int r,int trials,int L,int H,int mode){
    int depths[6]={96,192,384,768,1536,3072};
    if(trials>r-8)trials=r-8;
    int last=0;
    for(int k=0;k<6;k++){
        int depth=depths[k];
        if(depth>L)depth=L;
        int lim=trials;
        if(k==0 && lim>7)lim=7;
        if(k==1 && lim>23)lim=23;
        if(k==2 && lim>63)lim=63;
        if(k==3 && lim>255)lim=255;
        if(depth==L)lim=trials;
        for(int h=1;h<=lim;h+=2) {
            int methods[3]={-1,0,H};
            for(int u=0;u<3;u++){
                if(!(mode&(1<<u)))continue;
                u32 used;
                int t=solve(r,h,methods[u],depth,200000,&used);
                cost+=used;
                if(t>=0){
                    printf("%d,%d,%d,%d,%u\n",r,h,methods[u],t,used);
                    if(used>maxcost)maxcost=used;
                    return 1;
                }
            }
        }
        last=depth;
        if(last==L)break;
    }
    printf("%d,0,0,0,0\n",r);return 0;
}
int main(int argc,char**argv){
    if(argc<8)return 1;
    int lo=atoi(argv[1]),hi=atoi(argv[2]),trials=atoi(argv[3]),depth=atoi(argv[4]);
    int H=atoi(argv[5]),mode=atoi(argv[6]),step=atoi(argv[7]);
    if(lo<96 || hi>20000000 || H<0 || H>3000 || step<1||depth<1||depth>3072)return 2;
    int n=0,s=0;
    printf("R,h,H,length,nodes\n");
    for(int r=lo;r<=hi;r+=step){
        s+=seek(r,trials,depth,H,mode);
        if((++n&127)==0)fflush((void*)0);
    }
    printf("# checked=%d excluded=%d total=%llu peak=%u\n",n,s,cost,maxcost);
    return 0;
}

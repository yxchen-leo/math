/* Integer matrix operations for the 64151 comparison.
   All endpoints and rates are nonnegative upper bounds except for
   the explicitly named lower bounds.  T=10^10 scales heights.
   Bands for A use denominator 10000.  See verify.py. */
#if defined(NOCRT)
int __stdcall DllMainCRTStartup(void *m,unsigned r,void *x){return 1;}
#define API __declspec(dllexport)
#else
#define API
#endif
typedef unsigned long long u64;
typedef unsigned int u32;
enum {MID=32077, R=1800, LOW=MID-R, N=2*R+1, MAXD=64153};
static unsigned short common[N][N];
static u64 history[N][N];
static u64 target_history[N];
static u32 gcd32(u32 a,u32 b){
    while(b){
        u32 r=a%b;
        a=b;b=r;
    }
    return a;
}
static u64 min64(u64 a,u64 b){return a<b?a:b;}
static u64 max64(u64 a,u64 b){return a>b?a:b;}
static u64 up(u64 a,u64 b){return (a+b-1)/b;}

/* Conditional fraction not divisible by any driver which does not
   divide f. Positive association gives the product lower bound.
   Round it down, at each multiplication, in units 10^-12. */
API u64 init(u64 *free_fraction){
    u64 least=1000000000000ull;
    for(u32 f=2;f<=MAXD;f++){
        u64 p=1000000000000ull;
        for(u32 j=0;j<N;j++){
            u32 d=LOW+j, g=gcd32(f,d);
            if(f>=LOW&&f<LOW+N)common[f-LOW][j]=(f==d?0:g);
            if(d!=g)p=p*(d-g)/d;
        }
        if(f>=LOW&&f<LOW+N)free_fraction[f-LOW]=p;
        least=min64(least,p);
    }
    return least;
}

/* An upper bound on the normalized length of multiples of f_i
   previously selected by other central drivers, in units T.
   lo=0 disables the ordering test. */
API void costs(const u64 *upper,const u64 *lower,u32 lo,u64 *stolen){
    for(u32 i=0;i<N;i++){
        u64 sum=0;
        for(u32 j=0;j<N;j++){
            u64 h=min64(upper[j],upper[i]);
            if(lo!=0 && upper[j]<lower[i])
                h=min64(h,up(history[i][j]*10000,lo));
            sum+=up(common[i][j]*h,LOW+j);
        }
        stolen[i]=sum;
    }
}

/* Overlap charged to the driver divisible by 9, respectively by 3
   but not 9.  The other driver has strictly smaller gcd with 9. */
API void cross(const u64 *upper,u64 *overlap){
    for(u32 i=0;i<N;i++){
        u64 sum=0;
        u32 g=gcd32(LOW+i,9);
        if(g>1){
            for(u32 j=0;j<N;j++){
                if((LOW+j)%g!=0)
                    sum+=up(common[i][j]*min64(upper[j],upper[i]),LOW+j);
            }
        }
        overlap[i]=sum;
    }
}

/* At the end of a band, remember where a given competitor might
   have selected a multiple not yet reached by driver i.  For
   32059 only, also use the sharper comparison of the two rates. */
API u64 remember(const u64 *upper,const u64 *lower,u32 hi,const u64 *allowed){
    for(u32 i=0;i<N;i++){
        for(u32 j=0;j<N;j++){
            if(upper[j]>=lower[i])
                history[i][j]=max64(history[i][j],up(upper[j]*hi,10000));
        }
    }
    const u32 k=R-18;
    u64 sum=0;
    for(u32 j=0;j<N;j++){
        if(upper[j]>=lower[k] && allowed[j])
            target_history[j]=max64(target_history[j],up(upper[j]*hi,10000));
        sum+=up(common[k][j]*target_history[j],LOW+j);
    }
    return sum;
}

/* A269304: an independent integer walk for x86-64 clang, no floating point.
   Unsigned overflow is used only for arithmetic modulo a power of two.
   All data are passed as little-endian pairs of 64-bit limbs.
   Sorenson & Webster, arXiv:1509.00864, Theorem 1.1 (strict bounds). */
typedef unsigned long long U64;
typedef unsigned __int128 Wide;
typedef unsigned int U32;
#define API __declspec(dllexport)
#define INLINE __attribute__((always_inline)) static inline
#define RAD (((Wide)1) << 84)
#define MASK (RAD - 1)
#define CUT (((Wide)1) << 63)
#define PSI12 ((Wide)31866585783403115ULL * 10000000ULL + 1167461ULL)
#define PSI13 ((Wide)331704406467988738ULL * 10000000ULL + 5961981ULL)
static const U32 bases[]={2,3,5,7,11,13,17,19,23,29,31,37,41};
static U32 trial[600];
static U32 trial_size;

API void init_trial(void) {
    trial_size=0;
    for(U32 i=2;i<3000;i++) {
        U32 j=2;
        while(j*j<=i && i%j) j++;
        if(j*j>i) trial[trial_size++]=i;
    }
}
INLINE U64 inv_word(U64 a) {
    U64 x=(3*a)^2;   /* at least five correct low bits for odd a */
    for(int k=0;k<4;k++) x*=2-a*x;
    return x;
}
INLINE Wide inv_wide(Wide a) {
    Wide x=inv_word((U64)a);
    return (x*(2-a*x))&MASK;
}
/* n < 2^63. R=2^64, so xy + ((-xy/n) mod R)*n fits in 128 bits. */
INLINE U64 red64(U64 x,U64 y,U64 n,U64 inv) {
    Wide w=(Wide)x*y;
    U64 m=0-(U64)w*inv;
    U64 z=(U64)((w+(Wide)m*n)>>64);
    return z>=n ? z-n : z;
}
/* floor(xy/2^84), where x,y < 2^84. */
INLINE Wide high84(Wide x,Wide y) {
    U64 a=(U64)x,b=(U64)(x>>64),c=(U64)y,d=(U64)(y>>64);
    Wide middle=(((Wide)a*c)>>64)+(Wide)a*d+(Wide)b*c;
    return ((Wide)(b*d)<<44)+(middle>>20);
}
/* m = xy/n mod R, R=2^84. Subtract exactly. Quotient lies in (-n,n). */
INLINE Wide red84(Wide x,Wide y,Wide n,Wide inv) {
    Wide m=(x*y*inv)&MASK;
    Wide a=high84(x,y),b=high84(m,n);
    return a>=b ? a-b : a+(n-b);
}
INLINE Wide euclid(Wide x,Wide y) {
    while(y>>64) { Wide r=x%y; x=y; y=r; }
    if(!y) return x;
    U64 a=(U64)y,b=(U64)(x%y);
    while(b){U64 r=a%b; a=b; b=r;}
    return a;
}
INLINE U64 euclid64(U64 x,U64 y) {
    while(y){U64 r=x%y; x=y; y=r;}
    return x;
}
static int isprime64(U64 n,U64 inv) {
    int s=__builtin_ctzll(n-1);
    U64 d=(n-1)>>s;
    U64 unit=(U64)(((Wide)1<<64)%n);
    int num=n<341550071728321ULL?7:12;
    for(int j=0;j<num;j++) {
        U64 a=(U64)(((Wide)unit*bases[j])%n), t=d, u=unit;
        for(;;) {
            if(t&1) u=red64(u,a,n,inv);
            t>>=1;
            if(!t) break;
            a=red64(a,a,n,inv);
        }
        if(u==unit) continue;
        int i=0;
        while(u!=n-unit && ++i<s) u=red64(u,u,n,inv);
        if(u!=n-unit) return 0;
    }
    return 1;
}
static int isprime84(Wide n,Wide inv) {
    int s=0;
    Wide d=n-1;
    while(!(d&1)){d>>=1; ++s;}
    Wide unit=RAD%n;
    int num=n<PSI12?12:13;
    for(int j=0;j<num;j++) {
        Wide a=(unit*bases[j])%n, t=d, u=unit;
        for(;;) {
            if(t&1) u=red84(u,a,n,inv);
            t>>=1;
            if(!t) break;
            a=red84(a,a,n,inv);
        }
        if(u==unit) continue;
        int i=0;
        while(u!=n-unit && ++i<s) u=red84(u,u,n,inv);
        if(u!=n-unit) return 0;
    }
    return 1;
}
/* Pollard's rho. Use every second point in the difference product.
   The sequence is independent of the one in the C# scan. */
#define MAKE_RHO(NAME,TYPE,MUL,GCD,MAXBLOCK) \
static TYPE NAME(TYPE n, TYPE inv) { \
    for(U64 attempt=1;attempt<=36;attempt++) { \
        TYPE c=attempt*6+1; \
        TYPE y=71+attempt; \
        for(U32 size=8;size<=MAXBLOCK;size*=2) { \
            TYPE x=y; int restart=0; \
            for(U32 left=size;left && !restart;) { \
                TYPE prod=1; \
                U32 block=left>192?192:left; left-=block; \
                for(U32 j=0;j<block;j+=2) { \
                    y=MUL(y,y,n,inv)+c; if(y>=n)y-=n; \
                    y=MUL(y,y,n,inv)+c; if(y>=n)y-=n; \
                    prod=MUL(prod, x>y?x-y:y-x,n,inv); \
                } \
                TYPE f=GCD(n,prod); \
                if(f>1) { \
                    if(f<n) return f; \
                    restart=1; \
                } \
            } \
            if(restart) break; \
        } \
    } \
    /* Deterministic fallback is intentionally slow. */ \
    for(U64 a=3001;(Wide)a*a<=n;a+=2) if(n%a==0) return a; \
    return 0; \
}
MAKE_RHO(rho64,U64,red64,euclid64,524288U)
MAKE_RHO(rho84,Wide,red84,euclid,4194304U)

/* Complete factorisation of the remaining integer, including both children.
   Largest prime divisor is extracted only at the end. */
static Wide rough_largest(Wide n) {
    if(n<9000000U) return n;
    Wide a;
    if(n<CUT) {
        U64 r=(U64)n,inv=inv_word(r);
        if(isprime64(r,inv)) return n;
        a=rho64(r,inv);
    } else {
        Wide inv=inv_wide(n);
        if(isprime84(n,inv)) return n;
        a=rho84(n,inv);
    }
    if(a<2 || a>=n || n%a!=0) return 0;
    Wide b=n/a;
    Wide x=rough_largest(a),y=rough_largest(b);
    if(!x || !y) return 0;
    return x>y ? x : y;
}
static Wide largest(Wide n) {
    if(n==1) return 1;
    if(n==0 || n>=PSI13 || !trial_size) return 0;
    U32 j=0,last=1;
    /* Above 64 bits, use n mod p = (lo mod p + hi*2^64 mod p) mod p.
       Only actual divisors require a wide division. */
    while((n>>64) && j<trial_size) {
        U64 p=trial[j++];
        U64 rem=(((U64)n)%p+(U64)(n>>64)*((~0ULL%p)+1))%p;
        if(!rem) {
            last=(U32)p;
            do n/=p; while(n%p==0);
        }
    }
    if(n>>64) return rough_largest(n);
    U64 r=(U64)n;
    for(;j<trial_size;j++) {
        U32 p=trial[j];
        if((U64)p*p>r) return r>1 ? r : last;
        if(r%p==0) {
            last=p;
            do r/=p; while(r%p==0);
        }
    }
    return r>1 ? rough_largest(r) : last;
}
INLINE Wide read_pair(const U64 *p) { return (Wide)p[0] | ((Wide)p[1]<<64); }
INLINE void write_pair(U64 *p,Wide x) {p[0]=(U64)x;p[1]=(U64)(x>>64);}
API int walk_buffer(U64 *words,int count) {
    Wide x=read_pair(words);
    for(int i=1;i<=count;i++) {
        Wide p=largest(x);
        if(!p || x%p) return -i;
        x+=x/p+1;
        write_pair(words+2*i,x);
    }
    return count;
}
API void inspect_factor(U64 *buf) {write_pair(buf+2,largest(read_pair(buf)));}
API void inspect_mul(U64 *buf) {
    Wide x=read_pair(buf),y=read_pair(buf+2),n=read_pair(buf+4);
    if(n<CUT)
        write_pair(buf+6,red64((U64)x,(U64)y,(U64)n,inv_word((U64)n)));
    else write_pair(buf+6,red84(x,y,n,inv_wide(n)));
}

/* Continued-fraction sieve for D = product of the two squarefree kernels.
   D in [2,10^9]. Computes residues of the norm +1 fundamental unit in
   Z[sqrt(D)], optionally lifting a norm -1 period by squaring.
   A failure is reported as a negative code, never an empty result. */
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API __attribute__((visibility("default")))
#endif
typedef __UINT8_TYPE__ B;
typedef __UINT32_TYPE__ I;
typedef __UINT64_TYPE__ L;
typedef __uint128_t Z;
extern void *calloc(__SIZE_TYPE__,__SIZE_TYPE__);
extern void free(void *);
extern double sqrt(double);
#define CHECK(x) do{ if(!(x)) return -__LINE__; }while(0)
#define RANGE 1000000u
#define NC 12

static I gcd(I a,I b){while(b){I c=a%b;a=b;b=c;}return a;}
static I isprime(I x){
    if(x<2)return 0;
    if(!(x&1))return x==2;
    for(I y=3;y*y<=x;y+=2)if(x%y==0)return 0;
    return 1;
}
static I sqr(I n){
    I r=(I)sqrt(n);
    while((r+1)*(r+1)<=n)++r;
    while(r*r>n)--r;
    return r;
}
/* z<2^64. Reciprocal is floor((2^64-1)/m).
   The tentative quotient is short of the true one by at most 1. */
static inline L res(L z,L m,L inv){
    L t=z-(L)(((Z)z*inv)>>64)*m;
    return t<m?t:t-m;
}

static I cf(I D,I root,L mod,L *X,L *Y){
    L inv=(~(L)0)/mod;
    L x=1,y=0,xp=0,yp=1;
    I b=0,c=1,n=0;
    do{
        I a=(root+b)/c;
        /* a<=63244 and mod<=2*10^9 here. */
        L u=res(a*x+xp,mod,inv),v=res(a*y+yp,mod,inv);
        xp=x;yp=y;x=u;y=v;
        b=a*c-b;
        c=(D-b*b)/c;
        ++n;
        if(!c || b>root || c>2*root || n>=2000000u)return 0;
    }while(c!=1);
    if(n&1){
        *X=(2*x*x+1)%mod;
        *Y=(2*x*y)%mod;
    }else{
        *X=x;*Y=y;
    }
    return n;
}

/* Repeat just the first coordinate modulo a product of test primes.
   mod < 2^47. The initial period length is cross-checked. */
static L first(I D,I root,I len,L mod){
    L inv=(~(L)0)/mod,x=1,xp=0;
    I b=0,c=1;
    for(I j=0;j<len;j++){
        I a=(root+b)/c;
        L u=res(a*x+xp,mod,inv);
        xp=x;x=u;
        b=a*c-b;c=(D-b*b)/c;
        if(!c || c>2*root || b>root)return mod;
    }
    if(c!=1)return mod;
    return len&1?(L)(((Z)2*x*x+1)%mod):x;
}
typedef struct{I a,b,c,d;} Mat;
static inline Mat mul(Mat m,Mat n,I l){
    return (Mat){(m.a*n.a+m.b*n.c)%l,(m.a*n.b+m.b*n.d)%l,
                 (m.c*n.a+m.d*n.c)%l,(m.c*n.b+m.d*n.d)%l};
}
/* P_1=1, P_3=2X-1, P_(2k+3)=2X P_(2k+1)-P_(2k-1). */
static I term(I x,I p,I l){
    Mat m={2*x%l,l-1,1,0},r={1,0,0,1};
    for(I k=p/2;k;k>>=1){
        if(k&1)r=mul(r,m,l);
        m=mul(m,m,l);
    }
    return (r.a+r.b)%l;
}
static I sqmod(I x,I p){
    if(!x)return 1;
    I z=1;
    for(I a=(p-1)/2;a;a>>=1){
        if(a&1)z=z*x%p;
        x=x*x%p;
    }
    return z==1;
}
static const I primes[]={
    3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,
    79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,
    163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,
    241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,
    337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,
    431,433,439,443,449,457,461,463,467,479,487,491,499
};
#define NTEST (sizeof(primes)/sizeof(primes[0]))

static int further(I D,I root,I len,I P,L *out){
    for(I i=0;i<NTEST;){
        I stop=i;
        L mod=1;
        while(stop<NTEST && mod*primes[stop]<((L)1<<47))mod*=primes[stop++];
        CHECK(stop>i && mod<((L)1<<47));
        L U=first(D,root,len,mod);
        CHECK(U<mod);
        out[8]+=len;
        while(i<stop){
            I l=primes[i++];
            out[9]++;
            if(!sqmod(term((I)(U%l),P,l),l)){
                out[10]+=l;
                return 0;
            }
        }
    }
    return 1;
}
API int cf_data(I D,L *out){
    CHECK(2<=D && D<=1000000000u);
    I a=sqr(D);
    CHECK(a*a<D);
    L x,y;
    I k=cf(D,a,2*D,&x,&y);
    CHECK(k);
    out[0]=k;out[1]=x;out[2]=y;out[3]=D/gcd(D,(I)y);
    return 1;
}
/* The exception records store D, missing divisor, length, X, Y (mod 2D). */
API int pell(I low,I high,L *out,L *records,I max,I audit){
    CHECK(2<=low && low<=high && high<=1000000000u && high-low<RANGE);
    B *skip=calloc(high-low+1,1);
    CHECK(skip);
    for(I j=2;j*j<=high;++j){
        I w=j*j;
        for(I k=((low+w-1)/w)*w;k<=high;k+=w)skip[k-low]=1;
    }
    for(I t=0;t<NTEST;t++)CHECK(isprime(primes[t]));
    for(I D=low;D<=high;++D){
        if(skip[D-low])continue;
        I a=sqr(D);
        CHECK(a*a<D);
        L X,Y;
        I k=cf(D,a,2*D,&X,&Y);
        CHECK(k && X<2*D && Y<2*D);
        CHECK(X*X%(2*D)==(1+(L)D*(Y%2))%(2*D));
        I J=D/gcd(D,(I)Y);
        CHECK(J%2==1);
        out[0]++;out[1]+=k;out[2]+=J;
        out[3]+=(L)D*(X+3*Y);
        if(J!=1){
            /* If the missing divisor is prime, the only possible odd
               nontrivial index left by the square-class test is J. */
            if(!isprime(J))continue;
            out[4]++;
            if(!(X&1))continue;
            if(J>3 && (D==J || X%J!=1))continue;
            out[5]++;
            int r=further(D,a,k,J,out);
            if(r<0){free(skip);return r;}
            if(!r)continue;
        }else out[6]++;
        L hit=out[7]++;
        CHECK(hit<max);
        L *z=records+5*hit;
        z[0]=D;z[1]=J;z[2]=k;z[3]=X;z[4]=Y;
    }
    free(skip);
    if(audit)out[11]=NTEST;
    return 1;
}

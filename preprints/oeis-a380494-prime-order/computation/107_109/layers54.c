/* Signed digit channels for the 54 comparison. All arrays are caller-owned.
   m is coprime to 2*3*5*7*11. Blocks are [lo,hi). Channel 0 is positive
   and 1,2,3 are negative magnitudes. */
typedef unsigned char byte;
typedef unsigned int u32;
typedef unsigned long long u64;
typedef long long i64;
#ifdef _WIN32
#define EXPORT __declspec(dllexport)
#ifdef NO_C_RUNTIME
int __stdcall DllMainCRTStartup(void *m,u32 r,void *x) { return 1; }
#endif
#else
#define EXPORT
#endif
enum { W=862400,L=10000000,C=126,N=21,S=64 };
#define CW 2000000000000ULL
static int cap_v(u32 x,u32 p,int k) {
    int i=0;
    while(i<k && x%p==0){x/=p;i++;}
    return i;
}
EXPORT void init54(byte *digits, byte *classes, byte *low) {
    digits[0]=0;
    for(u32 i=1;i<L;i++)digits[i]=digits[i/10]+i%10;
    for(u32 i=0;i<L;i++) {
        low[i]=cap_v(i,2,6)+7*cap_v(i,5,2);
        if(i<W)classes[i]=low[i]+N*(cap_v(i,7,2)+3*cap_v(i,11,1));
    }
}

/* Direct route, used for products of two, three or four external primes.
   gcd(m*i,W)=gcd(i,W). The same routine can audit smaller moduli. */
EXPORT void direct54(u32 m,u32 blocks,u32 width,const byte *digits,const byte *classes,
                     const u32 *code,i64 *out) {
    u64 i=1;
    for (u32 j=0;j<blocks;j++){
        u64 end=((u64)(j+1)*width+m-1)/m;
        i64 *row=out+j*4*C;
        for(;i<end;i++){
            u64 x=i*m;
            u32 sum=digits[x/1000000]+digits[x%1000000];
            u32 k=code[sum];
            /* Channel 3 is debited on the compulsory set in the 54 test.
               Channels 0 and 1 are also used with arbitrary sums for 63. */
            if((k>>16)==3 && x<CW && i%54==0)continue;
            row[(k>>16)*C+classes[i%W]]+=k&65535;
        }
    }
}

/* Small m. Use d = m times a divisor of 49*11 and recover exact 7,11
   classes by differencing. The last seven digits fix the 2,5 cell.
   When 9|x, x/9 = ceil(high*10^7/9)+floor(low/9). */
EXPORT void fast54(u32 d,u32 blocks,u32 width,u32 col,const byte *digits,
                   const byte *low,const u32 *code,u32 *table,i64 *out) {
    for(u32 r=0;r<L;r++){
        u32 a=((r%d)*S+digits[r])*4*N;
        table[a+low[r]]++;
        table[a+((r/9)%3+1)*N+low[r]]++;
    }
    u32 top=blocks*(width/L),jump=L%d,rem=0;
    for(u32 a=0;a<top;a++){
        i64 *row=out+(a/(width/L))*4*C+col*N;
        const u32 *tab=table+rem*S*4*N;
        u32 skip=(3-((a*(u64)L+8)/9)%3)%3+1;
        for(u32 t=0;t<S;t++,tab+=4*N){
            u32 k=code[digits[a]+t];
            if(!k)continue;
            i64 *dst=row+(k>>16)*C;
            u32 v=k&65535;
            if((k>>16)==3 && a<CW/L){
                for(u32 u=0;u<N;u++){
                    u32 kept=tab[u]-((u%7) ? tab[skip*N+u]:0);
                    dst[u]+=(i64)v*kept;
                }
            } else {
                for(u32 u=0;u<N;u++)dst[u]+=(i64)v*tab[u];
            }
        }
        rem=rem>=jump ? rem-jump : rem+d-jump;
    }
}

/* Compute any one of the six columns of fast54 directly for large d. */
EXPORT void col54(u32 d,u32 blocks,u32 width,u32 col,const byte *digits,
                  const byte *low,const u32 *code,i64 *out) {
    u64 x=d;
    for (u32 j=0;j<blocks;j++){
        u64 end=(u64)(j+1)*width;
        i64 *row=out+j*4*C+col*N;
        for(;x<end;x+=d){
            u32 sum=digits[x/1000000]+digits[x%1000000];
            u32 k=code[sum];
            if((k>>16)==3 && x<CW && x%54==0)continue;
            row[(k>>16)*C+low[x%1000000]]+=k&65535;
        }
    }
}

/* Oscillation bounds for m*partial - total. The ordinary divisibility
   terms in each weight are handled separately in Python. */
EXPORT void fees54(u32 m,u32 stride,u32 n,const i64 *part,const i64 *whole,i64 *fees) {
    for(u32 g=0;g<C;g++){
        i64 hi[3]={0},lo[3]={0},curr[3]={0};
        for(u32 j=0;j<n;j++){
            const i64 *p=part+(u64)j*4*C+g;
            const i64 *b=whole+(u64)j*stride*4*C+g;
            i64 a[4]={0};
            for(u32 l=0;l<stride;l++)
                for(u32 t=0;t<4;t++)a[t]+=b[l*4*C+t*C];
            for(u32 t=0;t<4;t++)if(p[t*C]<0 || p[t*C]>a[t]) {fees[0]=-1;return;}
            i64 up[3]={(m-1)*p[0]+(a[1]-p[C]),a[2]-p[2*C],a[3]-p[3*C]};
            i64 dn[3]={(m-1)*p[C]+(a[0]-p[0]),(m-1)*p[2*C],(m-1)*p[3*C]};
            for(u32 t=0;t<3;t++) {
                if(curr[t]+up[t]>hi[t])hi[t]=curr[t]+up[t];
                if(curr[t]-dn[t]<lo[t])lo[t]=curr[t]-dn[t];
                curr[t]+=up[t]-dn[t];
            }
        }
        for(u32 t=0;t<3;t++)fees[t]+=hi[t]-lo[t];
    }
}

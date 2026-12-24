/*
 * Consecutive powerful and cube-full numbers. Exact, bounded search.
 * All numeric decisions use integers. Floating-point estimates are corrected
 * using exact powers. A character filter never decides a positive test.
 *
 * This is a fresh implementation. The factorization m=a^3 b^4 d^5 is classical.
 * See the accompanying proof and bibliography for context and external counts.
 * Requires a 64-bit Clang/GCC with __uint128_t. Build as a shared library.
 */
#ifdef _WIN32
#define EX __declspec(dllexport)
#else
#define EX __attribute__((visibility("default")))
#endif
typedef __UINT64_TYPE__ U;
typedef __UINT32_TYPE__ I;
typedef __UINT16_TYPE__ S;
typedef __UINT8_TYPE__ B;
typedef __uint128_t Z;
_Static_assert(sizeof(U)==8 && sizeof(I)==4 && sizeof(Z)==16, "integer widths");
extern void *calloc(__SIZE_TYPE__,__SIZE_TYPE__);
extern void free(void *);
extern void *memset(void *,int,__SIZE_TYPE__);
extern double sqrt(double);
extern double cbrt(double);

#define CHECK(x) do { if(!(x)) return -__LINE__; } while(0)
#define MAXY 32768u
#define MAXPR 3600u
#define SEG 65536u
#ifndef HBITS
#define HBITS 22u
#endif
#define TAB (1u << HBITS)
#define KMASK (TAB-1u)
#define KCHAR ((1u<<28)-1)
#define CFAIL (1u<<31)
#define NONUNIT (1u<<30)
#define MAXHITS 20
#define MODW 13000

static inline Z zi(U h,U l){ return ((Z)h<<64)+l; }
static inline Z sq(U x){return (Z)x*x;}
static inline Z cb(U x){return sq(x)*x;}
static inline Z fourth(U x){Z t=sq(x); return t*t;}
static inline Z fifth(U x){return fourth(x)*x;}
static inline Z eighth(U x){Z t=fourth(x);return t*t;}
static inline U root2(Z x){
    U r=(U)sqrt((double)x);
    while(sq(r+1)<=x) ++r;
    while(sq(r)>x) --r;
    return r;
}
static inline U root3(Z x){
    U r=(U)cbrt((double)x);
    while(cb(r+1)<=x) ++r;
    while(cb(r)>x) --r;
    return r;
}
static inline I root4(Z x){
    I r=(I)sqrt(sqrt((double)x));
    while(fourth(r+1)<=x) ++r;
    while(fourth(r)>x) --r;
    return r;
}
static inline I root5(Z x){
    I l=0,h=1u<<25;
    while(l+1<h){
        I m=(l+h)>>1;
        if(fifth(m)<=x)l=m;else h=m;
    }
    return l;
}
static inline I gcd32(I a,I b){
    while(b){I t=a%b;a=b;b=t;}
    return a;
}
/* For an odd d, multiplication by inv(d) modulo 2^128 gives the
   exact quotient iff its value lies in [0, floor((2^128-1)/d)]. */
typedef struct{Z inv,top;} Div;
static inline Div divider(I d){
    Z t=1;
    for(int j=0;j<7;j++) t*=2-(Z)d*t;
    return (Div){t,~(Z)0/d};
}
typedef struct{
    S *head,*prev;
    I p,pp,inv3;
} Root;
typedef struct{I p,full;} Pair;
static Div tests[MAXPR];
static Root roots[MAXPR];
static I countP=0, Y=0, biggestP=0, largestB=0, largestD=0;
static Z limM=0;
static I marks[12][MODW];
static I *offsets;
static Pair *pool;
static B *nonsqfree;
static int ready=0;

/* For odds ell use bit 1 for a nonsquare modulo ell. At 2 use
   the nontrivial character (2/r) on odd r modulo 8. Cohorts combine
   small moduli into one exact remainder operation. */
static const I chars[28]={2,3,5,7,11,13,17,19,23,29,31,37,41,43,
                          47,53,59,61,67,71,73,79,83,89,97,101,103,107};
static const I packs[12]={840,2431,12673,1147,1763,2491,3599,4757,
                          5767,7387,9797,11021};

static int build_marks(void){
    I i=0;
    for(I j=0;j<12;++j){
        I m=packs[j],factored=1;
        CHECK(m<=MODW);
        while(i<28 && m%chars[i]==0){
            I ell=chars[i],md=(ell==2?8:ell);
            B squares[110]={0},cubes[110]={0};
            for(I t=1;t<md;++t){
                squares[t*t%md]=1;
                cubes[t*t*t%md]=1;
            }
            for(I x=0;x<m;x++){
                I u=x%md;
                if(x%ell==0) marks[j][x]|=NONUNIT;
                if(ell==2 ? (u==3 || u==5) : !squares[u]) marks[j][x]|=1u<<i;
                if(!cubes[u]) marks[j][x]|=CFAIL;
            }
            factored*=md;++i;
        }
        CHECK(factored==m);
    }
    CHECK(i==28);
    return 1;
}

/* All moduli < 13000. The four 32-bit limbs times reduced coefficients
   have sum smaller than 2^48. Each remainder is at a compile-time divisor. */
#define PACK(J,M) marks[J][(a + b*((1ull<<32)%M) + c*(U)(((Z)1<<64)%M) + e*(U)(((Z)1<<96)%M))%M]
static inline I signature(Z x){
    U a=(I)x,b=(I)(x>>32),c=(I)(x>>64),e=(I)(x>>96);
    return PACK(0,840)|PACK(1,2431)|PACK(2,12673)|PACK(3,1147)|
           PACK(4,1763)|PACK(5,2491)|PACK(6,3599)|PACK(7,4757)|
           PACK(8,5767)|PACK(9,7387)|PACK(10,9797)|PACK(11,11021);
}
#undef PACK

/* Independent (slower) character definition for tests. */
EX I slow_signature(U h,U l){
    Z x=zi(h,l); I z=0;
    for(I i=0;i<28;i++){
        I p=chars[i], a=(I)(x%p);
        if(!a) z|=NONUNIT;
        if(p==2){ if((x&7)==3 || (x&7)==5)z|=1;continue; }
        I b=1;
        for(I j=0;j<(p-1)/2;j++)b=b*a%p;
        if(b!=1)z|=1u<<i;
        int cube=0;
        for(I j=1;j<p;j++) if(j*j*j%p==a)cube=1;
        if(!cube)z|=CFAIL;
    }
    if(!(x&1))z|=CFAIL; /* ignored for nonunits */
    return z;
}
EX I fast_signature(U h,U l){return signature(zi(h,l));}

/* Each entry K (mod p) lists ALL nonzero t with K*t^3=1 mod p.
   Construct by visiting t, never by assuming a number of roots. */
static int setup_prime(I p){
    I i=countP++;
    CHECK(i<MAXPR && p<=MAXY);
    I pp=p*p;
    Root *r=roots+i;
    r->p=p; r->pp=pp;
    if(p!=3){
        r->inv3=(p%3==2?(1+p)/3:(1+2*p)/3);
        CHECK(3*r->inv3%p==1);
    }
    if(p!=2){
        tests[i]=divider(p);
        CHECK(tests[i].inv*p==1);
    }
    r->head=calloc(p,sizeof(S)); r->prev=calloc(p,sizeof(S));
    S *inv=calloc(p,sizeof(S));
    CHECK(r->head && r->prev && inv);
    inv[1]=1;
    for(I t=1;t<p;t++){
        if(t!=1)inv[t]=(S)(p-(p/t)*inv[p%t]%p);
        I u=inv[t];
        CHECK(u*t%p==1);
        I k=u*u%p*u%p;
        r->prev[t]=r->head[k]; r->head[k]=(S)t;
    }
    free(inv);
    return 1;
}

/* Use index buckets, including all collisions. For r rough, nonsquare,
   noncube, r powerful implies r=p^3*b^2, with p>Y and b>Y.
   Thus p<=floor((max_n/Y^2)^(1/3)). */
EX int initialize(U high,U low,I y,U *sizes){
    CHECK(!ready && !Y);
    limM=zi(high,low); Y=y;
    CHECK(Y>107 && Y<=MAXY && limM>=2 && limM+1<eighth(Y));
    CHECK(limM < ((Z)1<<120));
    largestB=root4(limM); largestD=root5(limM);
    biggestP=(I)root3((limM+1)/sq(Y));
    CHECK(biggestP<((I)1<<30));
    CHECK(build_marks()==1);
    I z=Y>biggestP?Y:biggestP;
    B *comp=calloc((U)z+1,1);
    nonsqfree=calloc((U)largestB+1,1);
    offsets=calloc((U)TAB+1,sizeof(I));
    CHECK(comp && nonsqfree && offsets);
    for(I p=2;p<=z/p;p++) if(!comp[p])
        for(I j=p*p;j<=z;j+=p) comp[j]=1;
    for(I p=2;p<=Y;p++){
        if(!comp[p]){
            CHECK(setup_prime(p)==1);
            if(p<=largestB/p)
                for(I j=p*p;j<=largestB;j+=p*p) nonsqfree[j]=1;
        }
    }
    /* Y^8 > limM, hence Y >= sqrt(largestB). */
    CHECK(sq(Y)>largestB);
    I n=0;
    for(I p=Y+1;p<=biggestP;p++) if(!comp[p]){
        I q=signature(p);
        CHECK(!(q&NONUNIT));
        ++offsets[(q&KMASK)+1]; ++n;
    }
    for(I i=1;i<=TAB;++i) offsets[i]+=offsets[i-1];
    CHECK(offsets[TAB]==n);
    pool=calloc((U)n+1,sizeof(Pair));
    I *cur=calloc(TAB,sizeof(I));
    CHECK(pool && cur);
    for(I i=0;i<TAB;++i)cur[i]=offsets[i];
    for(I p=Y+1;p<=biggestP;p++)if(!comp[p]){
        I q=signature(p)&KCHAR;
        I ix=cur[q&KMASK]++;
        CHECK(ix<n);
        pool[ix]=(Pair){p,q};
    }
    for(I i=0;i<TAB;i++)CHECK(cur[i]==offsets[i+1]);
    free(cur);free(comp);
    sizes[0]=largestB;sizes[1]=largestD;sizes[2]=countP;
    sizes[3]=biggestP;sizes[4]=n;sizes[5]=TAB;
    ready=1;
    return 1;
}

/* Pre-stripped candidate. Return an exact yes/no. A negative return is an
   internal failure. Numbers not coprime to the character moduli are errors. */
static inline int rough(Z n, U *out){
    I ch=signature(n);
    if(ch&NONUNIT)return -__LINE__;
    I sig=ch&KCHAR;
    if(!sig && sq(root2(n))==n){out[5]++;return 1;}
    if(!(ch&CFAIL) && cb(root3(n))==n){out[6]++;return 1;}
    I ix=sig&KMASK;
    I end=offsets[ix+1];
    for(I i=offsets[ix];i<end;i++){
        if(pool[i].full==sig){
            I p=pool[i].p;
            out[7]++;
            if(n%p==0 && n%cb(p)==0){
                Z q=n/cb(p);
                if(sq(root2(q))==q){out[8]++;return 1;}
            }
        }
    }
    return 0;
}
/* If the sieve was applied, last is the number of primes through the
   largest small prime whose square divides n. If not use countP. */
static inline Z strip(Z n,I last){
    if(last && !((U)n&1)){
        if((U)n&2)return 0;
        do{n>>=1;}while(!((U)n&1));
    }
    for(I i=1;i<last;i++){
        Div t=tests[i];
        Z q=n*t.inv;
        if(q<=t.top){
            n=q*t.inv;
            if(n>t.top)return 0;
            while((q=n*t.inv)<=t.top)n=q;
        }
    }
    return n;
}
EX int check_number(U h,U l,U *out){
    Z x=zi(h,l);
    CHECK(ready && x && x<=limM+1);
    Z r=strip(x,countP);
    out[10]=(U)r;out[11]=(U)(r>>64);
    return r?rough(r,out):0;
}
/* Independent slow trial divisions to compare both the sieve and strip(). */
static Z strip_reference(Z n){
    for(I i=0;i<countP;i++){
        I p=roots[i].p;
        if(n%p==0){
            n/=p;
            if(n%p!=0)return 0;
            do{n/=p;}while(n%p==0);
        }
    }
    return n;
}

typedef struct{ I off,step,off2,step2,idx; } Event;
typedef struct{
    B bad[SEG];
    S last[SEG];
    Event ev[3*MAXPR];
} Block;

/* Each congruence class t mod p is paired with its lift t' mod p^2.
   For p=3 the lift is all of the class, or empty. */
static int progressions(Z k, U first, I plus, Event *ev){
    I n=0;
    for(I i=0;i<countP;i++){
        Root r=roots[i];
        I p=r.p, pp=r.pp;
        I v=(I)(k%pp);
        if(plus && v)v=pp-v;
        for(I t=r.head[v%p];t;t=r.prev[t]){
            I c3=(I)((U)t*t*t%pp);
            I u=(I)((U)c3*v%pp);
            CHECK(u%p==1 && n<3*MAXPR);
            I off=(I)((t+p-first%p)%p);
            I off2=0,step2=0;
            if(p!=3){
                I z=(u-1)/p;
                I a=(p-z)*t%p*r.inv3%p;
                I h=t+p*a;
                CHECK((U)h*h%pp*h%pp*v%pp==1);
                step2=pp;
                off2=(I)(((U)h+pp-first%pp)%pp);
            }else if(u==1){
                step2=p;
                off2=off;
            }
            ev[n++]=(Event){off,p,off2,step2,i+1};
        }
    }
    return (int)n;
}
static void sieve(Block *blk,I number,I len){
    memset(blk->bad,0,len);
    memset(blk->last,0,len*sizeof(S));
    for(I i=0;i<number;i++){
        Event *e=blk->ev+i;
        I j=e->off;
        for(;j<len;j+=e->step) ++blk->bad[j];
        e->off=j-len;
        if(e->step2){
            j=e->off2;
            for(;j<len;j+=e->step2){
                --blk->bad[j];
                blk->last[j]=(S)e->idx;
            }
            e->off2=j-len;
        }
    }
}
static inline int handle(Z m,U a,I b,I d,I plus,I last,I bad,I audit,U *out){
    if(m==1 && !plus){out[2]++;return 1;}
    Z n=plus?m+1:m-1;
    Z r=bad?0:strip(n,last);
    if(audit){
        CHECK(strip_reference(n)==r);
        CHECK(!bad || !r);
    }
    if(!r)return 1;
    out[3]++;out[4]+=(U)r;out[9]+=(U)(r>>64);
    int q=rough(r,out);
    if(q<0)return q;
    if(q){
        U hits=out[15]++;
        CHECK(hits<MAXHITS);
        U *v=out+16+5*hits;
        v[0]=a;v[1]=b;v[2]=d;v[3]=(U)m;v[4]=(U)(m>>64);
    }
    return 1;
}
static int search_line(Block *t,I b,I d,Z k,U amn,U amx,I plus,I cut,I audit,U *out){
    out[0]+=amx+1-amn;
    out[1]++;
    out[10]+=b;out[11]+=d;out[12]+=amn;out[13]+=amx;
    if(amx+1-amn<cut){
        for(U a=amn;a<=amx;a++){
            int ok=handle(k*cb(a),a,b,d,plus,countP,0,audit,out);
            if(ok<0)return ok;
        }
        return 1;
    }
    out[14]+=amx+1-amn;
    int number=progressions(k,amn,plus,t->ev);
    if(number<0)return number;
    for(U base=amn;base<=amx;base+=SEG){
        I len=amx+1-base>=SEG?SEG:(I)(amx+1-base);
        sieve(t,(I)number,len);
        for(I i=0;i<len;++i){
            if(!audit && t->bad[i])continue;
            U a=base+i;
            int ok=handle(k*cb(a),a,b,d,plus,t->last[i],t->bad[i],audit,out);
            if(ok<0)return ok;
        }
    }
    return 1;
}
/*
 * Search the closed index box intersected with lo<m<=hi. The box is split
 * outside this library for load balancing. All count/sum fields other than
 * the hit records are unsigned 64-bit counters (sums taken modulo 2^64).
 */
EX int scan(U lh,U ll,U hh,U hl,I dmn,I dmx,I bmn,I bmx,
            U amn,U amx,I plus,I cut,I audit,U *out){
    Z lo=zi(lh,ll),hi=zi(hh,hl);
    CHECK(ready && lo<hi && hi<=limM && dmn && bmn && amn && plus<=1);
    CHECK(dmn<=dmx && bmn<=bmx && amn<=amx && dmx<=largestD && bmx<=largestB);
    Block *t=calloc(1,sizeof(Block));
    CHECK(t);
    for(I d=dmn;d<=dmx;d++){
        if(nonsqfree[d])continue;
        Z dd=fifth(d);
        I top=root4(hi/dd);
        if(top>bmx)top=bmx;
        for(I b=bmn;b<=top;b++){
            if(nonsqfree[b] || (d!=1 && gcd32(b,d)!=1))continue;
            Z k=fourth(b)*dd;
            U left=lo?root3(lo/k)+1:1,right=root3(hi/k);
            if(left<amn)left=amn;
            if(right>amx)right=amx;
            if(left>right)continue;
            int ok=search_line(t,b,d,k,left,right,plus,cut,audit,out);
            if(ok<0){free(t);return ok;}
        }
    }
    free(t);
    return 1;
}


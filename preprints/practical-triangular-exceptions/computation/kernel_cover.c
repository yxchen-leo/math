/*
 * A sufficient cover for the squarefree part of 8 n + 1.
 * Usage: cc -O3 -std=c11 kernel_cover.c -o kernel_cover
 *        ./kernel_cover E [first_index end_index]
 * The modulus band is [2 W^2,8 W^2], W=2^E.  Candidates r=8*i+1
 * with first_index <= i < end_index are tested (defaults 0,4W).
 * All unproved r are printed. No claim of exception is made for them.
 */
#include <stddef.h>
#include <stdint.h>
#ifdef SMALL_CRT
extern int printf(const char *, ...);
extern unsigned long long strtoull(const char *,char **,int);
extern void *calloc(size_t,size_t);
extern void free(void *);
extern void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#endif

typedef unsigned long long Nat;
typedef uint64_t Word;
enum {K=53, FIRST=18, CELLS=256, LANES=CELLS/64, DEPTH=4};
typedef struct { Word w[LANES]; } Bits;
static unsigned P[K], choose[K+1][DEPTH+1], start[DEPTH+1];
static unsigned char sq[K][252], ready[1u<<FIRST];
static Bits *rule, cache[1u<<FIRST];
static Nat W, bottom, top, step, bands;
static unsigned codes;

static void fail(const char *s) {
    printf("ERROR %s\n",s);
    exit(1);
}
static void prepare(void) {
    unsigned n=0;
    for (unsigned p=3;p<=251;p+=2) {
        unsigned d=3;
        while (d*d<=p && p%d) d+=2;
        if (d*d<=p) continue;
        if (n==K) fail("prime list");
        P[n]=p;
        for (unsigned z=1;z<p;z++) sq[n][(z*z)%p]=1;
        n++;
    }
    if (n!=K) fail("incorrect number of primes");
    for (unsigned i=0;i<=K;i++) {
        choose[i][0]=1;
        for (unsigned j=1;j<=DEPTH && j<=i;j++)
            choose[i][j]=choose[i-1][j-1]+choose[i-1][j];
    }
    for (unsigned j=1;j<=DEPTH;j++) start[j]=start[j-1]+choose[K][j-1];
    codes=start[DEPTH]+choose[K][DEPTH];
    rule=calloc(codes,sizeof(Bits));
    if (!rule) fail("allocation");
}
static int full(Bits s) {
    Word both=UINT64_MAX;
    for (unsigned k=0;k<LANES;k++) both&=s.w[k];
    return both==UINT64_MAX;
}
static void add(Bits *s,const Bits *t) {
    for (unsigned k=0;k<LANES;k++) s->w[k]|=t->w[k];
}

/* u is odd, S=sigma(u), g=sum of u/q over its exact prime powers q.
   B is a power of two such that Bu is practical. Rank is the sum of
   binomial(i_j,j) with j starting at 1 and prime indices starting at 0.
   Thus a row can only be retrieved for the exact set of split primes. */
static void build(Nat u,Nat S,Nat g,Nat B,unsigned rank,unsigned next,unsigned depth) {
    if (depth) {
        unsigned code=start[depth]+rank;
        if (code>=codes || code>=start[depth]+choose[K][depth]) fail("rank");
        for (Nat b=B;b*u<=4*W;b*=2) {
            Nat M=b*u, G=(g*2>=u?M/2:b*(u-g));
            Nat lo=2*G*G, hi=M*(2*b-1)*S;
            if (lo>=top || hi<=bottom || hi<=lo) continue;
            Nat l=lo<=bottom?0:(lo-bottom+step-1)/step;
            Nat h=hi>=top?CELLS:(hi-bottom)/step;
            if (l>=h) continue;
            bands++;
            for (Nat i=l;i<h;i++)
                rule[code].w[i>>6]|=UINT64_C(1)<<(i&63);
        }
    }
    if (depth==DEPTH) return;
    for (unsigned i=next;i<K;i++) {
        Nat p=P[i],b=B;
        while ((2*b-1)*S+1<p) b*=2;
        if (b*u*p>4*W) break;
        unsigned n=rank+choose[i][depth+1];
        Nat q=p,s=1+p;
        for (;;) {
            build(u*q,S*s,g*q+u,b,n,i+1,depth+1);
            /* Omitting prime powers only makes the test less conclusive. */
            if (depth>=2 || p>=41 || (p>=11 && q>=p*p) || q>(4*W)/(b*u*p)) break;
            q*=p;
            s=s*p+1;
        }
    }
}

/* Add precisely the supports containing new index h and otherwise
   contained in the already selected increasing list t. */
static int extend(Bits *s,const unsigned *t,unsigned n,unsigned h) {
    add(s,rule+start[1]+h);
    if (full(*s)) return 1;
    unsigned a=start[2]+choose[h][2];
    unsigned b=start[3]+choose[h][3];
    unsigned c=start[4]+choose[h][4];
    for (unsigned i=0;i<n;i++) {
        add(s,rule+a+t[i]);
        if (full(*s)) return 1;
        unsigned w=b+choose[t[i]][2];
        unsigned v=c+choose[t[i]][3];
        for (unsigned j=0;j<i;j++) {
            add(s,rule+w+t[j]);
            if (full(*s)) return 1;
            unsigned x=v+choose[t[j]][2];
            for (unsigned k=0;k<j;k++) add(s,rule+x+t[k]);
            if (full(*s)) return 1;
        }
    }
    return 0;
}
static void build_cache(void) {
    for (unsigned i=0;i<FIRST;i++) {
        unsigned h=1u<<i;
        for (unsigned x=0;x<h;x++) {
            if (ready[x]) {ready[h+x]=1;continue;}
            unsigned t[FIRST],n=0;
            for (unsigned j=0;j<i;j++) if (x>>j&1) t[n++]=j;
            cache[h+x]=cache[x];
            ready[h+x]=(unsigned char)extend(cache+h+x,t,n,i);
        }
    }
}

/* A periodic table encodes which of a small group of primes split.
   Its argument is the index i, and r=8i+1. Check the periods directly. */
static unsigned t0[15015],t1[7429],t2[33263],t3[82861],t4[3127],t5[4087];
static void table(unsigned *t,unsigned period,unsigned lo,unsigned hi) {
    for (unsigned j=lo;j<hi;j++) {
        if (period%P[j]) fail("period");
        for (unsigned i=0;i<period;i++)
            if (sq[j][(8*i+1)%P[j]]) t[i]|=1u<<j;
    }
}
static int additional(Nat r,unsigned x) {
    Bits s=cache[x];
    unsigned t[K],n=0;
    for (unsigned j=0;j<FIRST;j++) if (x>>j&1) t[n++]=j;
    for (unsigned j=FIRST;j<K;j++) if (sq[j][r%P[j]]) {
        if (extend(&s,t,n,j)) return 1;
        t[n++]=j;
    }
    return 0;
}
static Nat parse(const char *arg) {
    char *end=NULL;
    Nat v=strtoull(arg,&end,10);
    if (end==arg || *end) fail("number");
    return v;
}
int main(int argc,char **argv) {
    if (argc!=2 && argc!=4) fail("usage");
    Nat e=parse(argv[1]);
    if (e<16 || e>26 || sizeof(size_t)<8) fail("range or platform");
    W=1ULL<<e;
    bottom=2*W*W;top=8*W*W;step=(top-bottom)/CELLS;
    Nat first=argc==2?0:parse(argv[2]),end=argc==2?4*W:parse(argv[3]);
    if (first>=end || end>(1ULL<<48)) fail("indices");
    prepare();
    build(1,1,0,1,0,0,0);
    build_cache();
    table(t0,15015,0,5);
    table(t1,7429,5,8);
    table(t2,33263,8,11);
    table(t3,82861,11,14);
    table(t4,3127,14,16);
    table(t5,4087,16,FIRST);
    Nat extra=0,left=0;
    printf("# e=%llu first=%llu end=%llu bands=%llu\n",e,first,end,bands);
    for (Nat i=first;i<end;i++) {
        unsigned x=t0[i%15015]|t1[i%7429]|t2[i%33263]|t3[i%82861]|t4[i%3127]|t5[i%4087];
        if (ready[x]) continue;
        extra++;
        Nat r=8*i+1;
        if (additional(r,x)) continue;
        printf("%llu\n",r);
        left++;
    }
    printf("# checked=%llu extra=%llu left=%llu\n",end-first,extra,left);
    free(rule);
#ifndef SMALL_CRT
    if (ferror(stdout)) return 5;
#endif
    return 0;
}

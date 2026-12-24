/* Exact sweep of the moving dyadic window. The companion Python driver
   supplies all rational-power cutoffs as integers. C11 with __uint128_t. */
#include <stdint.h>
#if __has_include(<stdio.h>)
#include <stdio.h>
#include <stdlib.h>
#else
/* Lean's Windows clang distribution ships the CRT but no C library headers. */
extern int printf(const char *, ...);
extern int scanf(const char *, ...);
extern void *calloc(unsigned long long, unsigned long long);
extern void free(void *);
extern void exit(int);
extern int fflush(void *);
#endif

typedef unsigned long long U;
typedef unsigned int W;
typedef unsigned char Byte;
typedef __uint128_t Big;
#define CHECK(x) do { if (!(x)) { printf("check_failed_at_%d\n", __LINE__); exit(3); } } while (0)
#ifndef BLOCK
#define BLOCK 32768
#endif
#define MAX_R 4096
#define MAX_P 200000

typedef struct { U h, s, t; } Counts;
typedef struct { U n; Counts c; } Point;
static U limit, co_limit, end_time[MAX_R], snapshot, previous, lower;
static Counts live, remove_at[MAX_R];
static Point low, high;
static W nr, next_r, primes[MAX_P], np;
static Byte *comp, q_bad[3*BLOCK];
static W p_min[3*BLOCK];

static U total(Counts c) { return c.h+c.s+c.t; }
static U odd(Counts c) { return c.h+c.t; }

static void print_point(Point p) {
    printf(",%llu,%llu,%llu,%llu", p.n, p.c.h, p.c.s, p.c.t);
}
static void observe(U n) {
    CHECK(n>previous && n<=limit);
    previous=n;
    if (n<100) return;
    Point p={n,live};
    CHECK(total(live)>0);
    if (n==snapshot || n==limit) {
        /* Minimum and maximum refer to the preceding half-open block [lower,n). */
        if (lower) {
            printf("%llu,%llu",lower,n-1);
            print_point(low); print_point(high); print_point(p);
            printf("\n"); fflush(0);
        }
        lower=n; low=high=p; snapshot*=10;
    }
    if ((Big)odd(live)*total(low.c)<(Big)odd(low.c)*total(live)) low=p;
    if ((Big)odd(live)*total(high.c)>(Big)odd(high.c)*total(live)) high=p;
}

static U next_special(void) {
    U z=next_r<=nr ? end_time[next_r] : limit+1;
    if (snapshot<z) z=snapshot;
    return z>limit ? limit : z;
}
static void expire(U n) {
    while (next_r<=nr && end_time[next_r]==n) {
        Counts d=remove_at[next_r++];
        CHECK(d.h==0 && live.s>=d.s && live.t>=d.t);
        live.s-=d.s; live.t-=d.t;
    }
}
static void change(Counts *c, W kind, int dir) {
    U *v=kind==1 ? &c->h : (kind==2 ? &c->s : &c->t);
    if (dir==1) ++*v;
    else { CHECK(*v>0); --*v; }
}
static void step(U n, W kind, int dir) {
    if (n>limit) return;
    for (;;) {
        U z=next_special();
        if (z>=n) break;
        expire(z); observe(z);
    }
    expire(n);
    if (kind) change(&live,kind,dir);
    observe(n);
}

static W is_prime(U m) {
    CHECK(m>=3 && (m&1) && m<=co_limit);
    return comp[m>>1]==0;
}
static void make_table(void) {
    comp=calloc(co_limit/2+1,1);
    CHECK(comp);
    for (U r=3;r*r<=co_limit;r+=2)
        if (!comp[r>>1])
            for (U n=r*r; n<=co_limit;n+=2*r) comp[n>>1]=1;
    for (U r=5;r*r<=2*limit;r+=2)
        if (is_prime(r)) {
            CHECK(np<MAX_P); primes[np++]=(W)r;
        }
}
/* q=6i+1, p=12i+1. For r>=5 prime we have r^2=1 mod 12.
   Descending order overwrites p_min with the least divisor, starting at r^2. */
static void segment(U lo, W count, W offset) {
    for (W i=offset;i<offset+count;++i) { q_bad[i]=0; p_min[i]=0; }
    U hi=lo+count;
    for (W j=np;j>0;--j) {
        U r=primes[j-1], a=(r*r-1)/12;
        if (a>=hi) continue;
        U b=2*a;
        if (a<lo) a+=((lo-a+r-1)/r)*r;
        if (b<lo) b+=((lo-b+r-1)/r)*r;
        for (U i=a;i<hi;i+=r) p_min[offset+(W)(i-lo)]=(W)r;
        for (U i=b;i<hi;i+=r) q_bad[offset+(W)(i-lo)]=1;
    }
}
static W kind_of(U q, W r) {
    if (!r) return 1;
    U p=2*q-1;
    CHECK(p%r==0 && (U)r*r<=p);
    /* A surviving p has at most three factors. */
    return is_prime(p/r) ? 2 : 3;
}
static U cutoff(W r) { return r==0 || r>nr ? limit+1 : end_time[r]; }

static void enter(U q, W j, int initial) {
    if (q_bad[j] || q>limit) return;
    W r=p_min[j];
    U t=cutoff(r);
    if (t<=(initial ? 60 : q)) return;
    W k=kind_of(q,r);
    if (initial) change(&live,k,1); else step(q,k,1);
    if (t<2*q && t<=limit) { CHECK(r>0 && r<=nr); change(&remove_at[r],k,1); }
}
static void leave(U q, W j) {
    if (q_bad[j] || 2*q>limit) return;
    W r=p_min[j];
    if (cutoff(r)>=2*q) step(2*q,kind_of(q,r),-1);
}

int main(void) {
    CHECK(scanf("%llu%llu%u",&limit,&co_limit,&nr)==3);
    CHECK(limit>=1000 && limit<=1000000000000ULL && nr<MAX_R && nr>=5);
    for (W r=2;r<=nr;++r) {
        CHECK(scanf("%llu",&end_time[r])==1);
        CHECK(end_time[r]>end_time[r-1] && end_time[r]<=limit);
    }
    CHECK(end_time[3]<=60 && 60<end_time[5]);
    make_table();
    printf("L,U,minN,minH,minS,minT,maxN,maxH,maxS,maxT,N,H,S,T\n");
    snapshot=100; next_r=5; previous=60;
    /* Starting at N=60, candidates satisfy q=1 mod 6. */
    segment(5,5,0);
    for (W j=0;j<5;++j) enter(31+6*j,j,1);
    for (U lo=5; 12*lo<=limit; lo+=BLOCK) {
        W k=(W)((limit/12-lo+1)<BLOCK ? limit/12-lo+1 : BLOCK);
        segment(2*lo,2*k,0);
        segment(lo,k,2*k);
        for (W j=0;j<k;++j) {
            U n=12*(lo+j);
            enter(n+1,2*j,0);
            leave(n/2+1,2*k+j);
            enter(n+7,2*j+1,0);
        }
    }
    if (previous<limit) step(limit,0,0);
    free(comp);
    return 0;
}

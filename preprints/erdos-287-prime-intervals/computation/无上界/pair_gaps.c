/* Enumerate S in increasing order, with exact counts, record gaps and
   histograms.  Record statistics include q=2,3; e.g. the first gap is 1.
   Each histogram is cumulative through gaps whose right endpoint is at most x.
   Read an upper bound, in [100, 10^13], on stdin. No floating point. */
#include <stdint.h>
#if __has_include(<stdio.h>)
#include <stdio.h>
#include <stdlib.h>
#else
extern int printf(const char *, ...);
extern int scanf(const char *, ...);
extern void exit(int);
extern int fflush(void *);
#endif

typedef unsigned long long U;
typedef unsigned int W;
typedef unsigned char Byte;
#define CHECK(x) do { if (!(x)) { printf("error_at_line_%d\n",__LINE__); exit(1); } } while(0)
#define PERIOD 85085u                     /* 5 * 7 * 11 * 13 * 17 */
#ifndef MULT
#define MULT 5u
#endif
#define LENGTH (MULT*PERIOD)
#define ROOT 4472140
#define HIST 4194304
#define NPR 330000
typedef struct { W step; U p,q; } Strike;
static Byte mark[LENGTH], wheel[PERIOD], comp[ROOT+1];
static Strike cross[NPR];
static U count, left, maxgap, last, check, hist[HIST], high, ticks[40];
static W nt, index_tick, ns;

static void report(U x) {
    printf("N,%llu,%llu,%llu,%llu,%llu,%llu\n",x,count,last,maxgap,left,check);
    U mass=0, sum=0;
    for(W i=1;i<=maxgap;++i) if(hist[i]) {
        printf("H,%llu,%u,%llu\n",x,i,hist[i]);
        mass+=hist[i]; sum+=hist[i]*i;
    }
    CHECK(mass+1==count && sum+2==last);
    fflush(0);
}

static void entry(U q) {
    while(index_tick<nt && ticks[index_tick]<q) report(ticks[index_tick++]);
    CHECK(q>last && q<=high && (q<=3 || q%6==1));
    if(last) {
        U d=q-last;
        CHECK(d<HIST && (last<=3 || d%6==0));
        ++hist[d];
        if(d>maxgap) {
            maxgap=d; left=last;
            printf("R,%llu,%llu,%llu,%llu\n",count,last,q,d);
        }
    }
    ++count; last=q;
    check=check*0x9e3779b97f4a7c15ULL+q; /* arithmetic modulo 2^64 */
}

static void prepare(void) {
    for(U i=2;i*i<=ROOT;++i) if(!comp[i])
        for(U j=i*i;j<=ROOT;j+=i) comp[j]=1;
    for(U p=5;p*p<=2*high-1;++p) if(!comp[p]) {
        U t=(p*p-1)/12;
        CHECK(12*t+1==p*p);
        if(p<=17) {
            for(U i=t%p;i<PERIOD;i+=p) wheel[i]=1;
            for(U i=(2*t)%p;i<PERIOD;i+=p) wheel[i]=1;
        }
        CHECK(ns<NPR);
        cross[ns++]=(Strike){(W)p,t,2*t};
    }
}

/* i=0 does not represent a prime. The first segment avoids eliminating
   primes equal to a sieving prime. In later segments reuse the small wheel.
   The first index in each progression is where 12i+1 or 6i+1 equals p^2.
   For p>=5, p^2=1 (mod 12); every composite has a factor <= its square root. */
static void sieve(U lo, W len) {
    U end=lo+len;
    if(lo) {
        for(W z=0;z<MULT;++z)
            for(W i=0;i<PERIOD;++i) mark[z*PERIOD+i]=wheel[i];
    }
    for(W j=lo ? 5u : 0u;j<ns;++j) {
        Strike *c=&cross[j];
        if(c->p>=end && (U)c->step*c->step>=12*end+1) break;
        U i=c->p;
        for(;i<end;i+=c->step) mark[i-lo]=1;
        c->p=i;
        i=c->q;
        for(;i<end;i+=c->step) mark[i-lo]=1;
        c->q=i;
    }
    for(W i=(lo==0);i<len;++i)
        if(!mark[i]) entry(6*(lo+i)+1);
}

int main(void) {
    CHECK(scanf("%llu",&high)==1 && high>=100 && high<=10000000000000ULL);
    CHECK(sizeof(U)==8 && sizeof(W)==4 && MULT>=1);
    for(U i=100;i<=high;i*=10) {
        if(i<high) ticks[nt++]=i;
        if(5*i<high) ticks[nt++]=5*i;
    }
    ticks[nt++]=high;
    prepare(); entry(2); entry(3);
    U stop=(high-1)/6+1;
    for(U lo=0;lo<stop;lo+=LENGTH)
        sieve(lo,(W)(stop-lo<LENGTH ? stop-lo : LENGTH));
    while(index_tick<nt) report(ticks[index_tick++]);
    return 0;
}

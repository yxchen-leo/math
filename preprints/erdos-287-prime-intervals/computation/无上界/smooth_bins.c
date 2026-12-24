/* Prefix counts for the smooth weight certificate. Only integer arithmetic.
   At a prime q>=5 classify 2q-1 by its least prime divisor r if it is
   composite, using the bin 2^(j-1)<r<2^j. Bin zero is a prime partner.
   Bins at q=2,3 are both zero. */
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
typedef unsigned char B;
#define REQUIRE(x) do { if (!(x)) { printf("error_at_%d\n", __LINE__); exit(1); } } while (0)
#define ROOT 4472140
#define NPR 330000
#define M 8192
#define BINS 24
#ifndef BLOCK
#define BLOCK 262144u
#endif
static B composite[ROOT+1], plus[BLOCK], minus[BLOCK];
typedef struct {U x,y,z; W r,w;} Strike;
static Strike cross[NPR];
static U points[M], h[BINS];
static W count, cur, ns, active;
static void output(void) {
    printf("%llu",points[cur++]);
    for(W i=0;i<BINS;i++) printf(",%llu",h[i]);
    printf("\n");
    fflush(0);
}
static void entry(U q, B t) {
    while(cur<count && points[cur]<q) output();
    ++h[t];
}

static void prepare(U hi) {
    for(U r=2;r*r<=ROOT;++r)
        if(!composite[r]) for(U i=r*r;i<=ROOT;i+=r) composite[i]=1;
    for(U r=5;r*r<=2*hi-1;++r) if(!composite[r]) {
        REQUIRE(ns<NPR);
        U x=(r*r-1)/12;
        U y=2*x;
        U z=(r*(r+(r%6==1 ? 4 : 2))+1)/6;
        REQUIRE(12*x+1==r*r && (6*z-1)%r==0 && 6*z-1>r*r);
        W w=0;
        for(U a=r;a;a>>=1) ++w;
        REQUIRE(w<BINS);
        cross[ns++]=(Strike){x,y,z,(W)r,w};
    }
}
/* i>=1.  p=12i+1 for q=6i+1. For the other residue q=6i-1 the
   partner is always divisible by 3.  The first multiple >=r^2
   of an odd prime r>=5 in the sequence 6i-1 is r*(r+4) (r=1 mod 6)
   or r*(r+2) (r=5 mod 6).  For p, smaller factors overwrite larger ones.
   For q, a separate strike always wins over the factor bin. */
static void sieve(U lo,W len,U high) {
    U end=lo+len;
    while(active<ns && (U)cross[active].r*cross[active].r<12*end+1) ++active;
    W use=active;
    for(W j=0;j<len;j++) plus[j]=minus[j]=0;
    for(W a=use;a;--a) {
        Strike *c=&cross[a-1]; U i=c->x;
        for(;i<end;i+=c->r) plus[i-lo]=(B)c->w;
        c->x=i;
    }
    for(W a=0;a<use;a++) {
        Strike *c=&cross[a];
        if((U)c->r*c->r>=6*end+1) break;
        U i=c->y;
        for(;i<end;i+=c->r) plus[i-lo]=255;
        c->y=i;
        i=c->z;
        for(;i<end;i+=c->r) minus[i-lo]=1;
        c->z=i;
    }
    for(W j=0;j<len;j++) {
        U t=6*(lo+j);
        if(!minus[j] && t-1<=high) entry(t-1,2);
        if(plus[j]!=255 && t+1<=high) entry(t+1,plus[j]);
    }
}

int main(void) {
    REQUIRE(scanf("%u",&count)==1 && count && count<=M);
    for(W a=0;a<count;a++) {
        REQUIRE(scanf("%llu",&points[a])==1);
        if(a) REQUIRE(points[a]>points[a-1]);
    }
    U high=points[count-1];
    REQUIRE(high>=100 && high<=10000000000000ULL);
    prepare(high); entry(2,0); entry(3,0);
    U end=(high+1)/6+1;
    for(U lo=1;lo<end;lo+=BLOCK)
        sieve(lo,(W)(end-lo<BLOCK ? end-lo : BLOCK),high);
    while(cur<count) output();
    return 0;
}

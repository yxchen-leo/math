/* Independent prefix queries for audit.py. Wheel modulo 30, ascending
   divisors, no table of prime cofactors and no moving event stream. */
#include <stdint.h>
#if __has_include(<stdio.h>)
#include <stdio.h>
#include <stdlib.h>
#else
extern int printf(const char *, ...);
extern int scanf(const char *, ...);
extern void *calloc(unsigned long long, unsigned long long);
extern void exit(int);
#endif
typedef unsigned long long U;
typedef unsigned int W;
typedef unsigned char Byte;
#define REQUIRE(x) do { if (!(x)) { printf("audit_failed_at_%d\n",__LINE__); exit(4); } } while(0)
#define WIDTH 65536
#define TAG 0x80000000u
#define K 4096
#define PMAX 1500000
#define NPMAX 150000
typedef struct {U n,h,s,t; W z;} Query;
typedef struct {U loq,lop; W r;} Prime;
static Prime pr[NPMAX];
static Byte crossed[PMAX], notq[WIDTH];
static W least[WIDTH], np,nq;
static Query *query;
static U limit,ns[K],nt[K];

static U first(W a,W b,W r) {
    /* i=(kr-b)/a is the first index with ai+b>=r^2 and r | ai+b. */
    W k=r;
    while (((U)k*r-b)%a) ++k;
    return ((U)k*r-b)/a;
}

static void lane(W a) {
    U start=5000/30, last=limit/30, h=0,s=0,t=0;
    W iq=0;
    for (W j=0;j<np;++j) {
        W r=pr[j].r;
        pr[j].loq=first(30,a,r); pr[j].lop=first(60,2*a-1,r);
        if (pr[j].loq<start) pr[j].loq+=((start-pr[j].loq+r-1)/r)*r;
        if (pr[j].lop<start) pr[j].lop+=((start-pr[j].lop+r-1)/r)*r;
    }
    for (W r=0;r<K;++r) ns[r]=nt[r]=0;
    for (U base=start;base<=last;base+=WIDTH) {
        U stop=last+1<base+WIDTH ? last+1 : base+WIDTH;
        for (W j=0;j<WIDTH;++j) {least[j]=0; notq[j]=0;}
        for (W j=0;j<np;++j) {
            Prime *d=&pr[j]; W r=d->r;
            if ((U)r*r>60*stop) break;
            for (; d->loq<stop; d->loq+=r) notq[d->loq-base]=1;
            for (; d->lop<stop; d->lop+=r) {
                W *entry=&least[d->lop-base];
                if (*entry) *entry|=TAG; else *entry=r;
            }
        }
        for (U i=base;i<stop;++i) {
            U q=30*i+a;
            while (iq<nq && query[iq].n<q) {
                Query *v=&query[iq++]; U es=0,et=0;
                for(W r=7;r<=v->z;++r){es+=ns[r];et+=nt[r];}
                v->h+=h; v->s+=s-es; v->t+=t-et;
            }
            if (q<=5000 || q>limit || notq[i-base]) continue;
            W w=least[i-base];
            if (!w) { ++h; continue; }
            W r=w & ~TAG; U p=2*q-1, rr=(U)r*r;
            if (rr<=p/rr) continue; /* r^4<=p makes this q permanently ineligible. */
            if ((w&TAG) || (rr!=p && rr*r<=p && p%rr==0)) {
                ++t; if (r<K) ++nt[r];
            } else {
                ++s; if (r<K) ++ns[r];
            }
        }
    }
    while (iq<nq) {
        Query *v=&query[iq++]; U es=0,et=0;
        for(W r=7;r<=v->z;++r){es+=ns[r];et+=nt[r];}
        v->h+=h; v->s+=s-es; v->t+=t-et;
    }
}
int main(void) {
    REQUIRE(scanf("%u",&nq)==1 && nq>0);
    query=calloc(nq,sizeof(Query)); REQUIRE(query);
    for (W j=0;j<nq;++j) {
        Query *u=&query[j];
        REQUIRE(scanf("%llu%u",&u->n,&u->z)==2);
        REQUIRE(5000<=u->n && u->n<=1000000000000ULL && 5<=u->z && u->z<K);
        if (j) REQUIRE(u->n>=query[j-1].n);
    }
    limit=query[nq-1].n;
    for (W r=2;(U)r*r<=2*limit;++r) {
        if (crossed[r]) continue;
        if (r>=7) { REQUIRE(np<NPMAX); pr[np++].r=r; }
        for (U u=(U)r*r;u<PMAX;u+=r) crossed[u]=1;
    }
    lane(1); lane(7); lane(19);
    for (W j=0;j<nq;++j) {
        Query *u=&query[j]; printf("%llu %llu %llu\n",u->h,u->s,u->t);
    }
    return 0;
}

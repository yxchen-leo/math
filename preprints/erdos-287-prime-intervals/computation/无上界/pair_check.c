/* Independent verification for pair_gaps.c. First use an ordinary prime
   table. Then sieve t in q=30t+1,30t+7,30t+19 by roots, keeping a
   three-bit mask per t. Rolling indices use 32-bit relative offsets.
   Prime divisors may be larger than their cofactors here. */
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
typedef unsigned W;
typedef unsigned char B;
#define REQUIRE(x) do{if(!(x)){printf("failed_line_%u\n",__LINE__);exit(5);}}while(0)
#define CYCLE (7*11*13*17*19)
#ifndef COPIES
#define COPIES 1
#endif
#define WIDTH (CYCLE*COPIES)
#define PREFIX (60*WIDTH)
#define K 330000
static B sieve[PREFIX], init[CYCLE], allowed[WIDTH];
typedef struct { W p, first[6]; } Prime;
static Prime pr[K];
static W num, active;
static U length, visited, last, big, start, code, endpoint, freq[2000000];

static void snapshot(void) {
    printf("N,%llu,%llu,%llu,%llu,%llu,%llu\n",endpoint,visited,last,big,start,code);
    for(W i=1;i<=big;++i) if(freq[i])
        printf("H,%llu,%u,%llu\n",endpoint,i,freq[i]);
    fflush(0);
    if(endpoint==length) endpoint=length+1;
    else {
        U base=endpoint;
        while(base%10==0) base/=10;
        REQUIRE(base==1 || base==5);
        endpoint*=base==1 ? 5:2;
        if(endpoint>length) endpoint=length;
    }
}

static void take(U q) {
    if(q>length) return;
    while(endpoint<q) snapshot();
    if(visited!=0) {
        U d=q-last;
        REQUIRE(q>last && d<(sizeof freq / sizeof *freq));
        if(++freq[d]==1 && d>big) {
            big=d; start=last;
            printf("R,%llu,%llu,%llu,%llu\n",visited,last,q,big);
        }
    }
    code=11400714819323198485ULL*code+q;
    last=q;
    ++visited;
}

/* Relative to the segment starting at 'base', solve A*t+B=0 mod p.
   Find the residue k mod A with p*k=B mod A, so t=(p*k-B)/A.
   A in {30,60}, p>=7 prime. */
static W root(W p,W A,W b,U base) {
    U k=A;
    while((p*k-b)%A!=0) ++k;
    return (W)(((p*k-b)/A+p-(base%p))%p);
}

static void setup(void) {
    sieve[0]=sieve[1]=1;
    for(U p=2;p*p<PREFIX;++p) if(!sieve[p])
        for(U s=p*p;s<PREFIX;s+=p) sieve[s]=1;
    for(W q=2;q<PREFIX/2 && q<=length;++q) if(!sieve[q] && !sieve[2*q-1]) take(q);
    for(W t=0;t<CYCLE;++t) init[t]=7;
    for(W p=7;(U)p*p<=2*length;++p) if(!sieve[p]) {
        REQUIRE(num<K);
        Prime c={p,{0}};
        U base=((U)p*p/PREFIX)*WIDTH;
        if(base<WIDTH) base=WIDTH;
        for(W j=0;j<3;++j) {
            W a=j==0?1:(j==1?7:19);
            c.first[j]=root(p,30,a,base);
            c.first[j+3]=root(p,60,2*a-1,base);
            if(p<=19) {
                for(W i=c.first[j];i<CYCLE;i+=p) init[i]&=~(1u<<j);
                for(W i=c.first[j+3];i<CYCLE;i+=p) init[i]&=~(1u<<j);
            }
        }
        if(p>19) pr[num++]=c;
    }
}

#define ELIMINATE(j,m) do { W x=c->first[j]; \
    while(x<WIDTH) {allowed[x]&=(m); x+=p;} c->first[j]=x-WIDTH; } while (0)

static void block(U base) {
    for(W j=0;j<COPIES;++j)
        for(W i=0;i<CYCLE;++i) allowed[i+j*CYCLE]=init[i];
    while(active<num && (U)pr[active].p*pr[active].p < (base+WIDTH)*60) ++active;
    for(W r=0;r<active;++r) {
        Prime *c=&pr[r];
        W p=c->p;
        ELIMINATE(0,6); ELIMINATE(1,5); ELIMINATE(2,3);
        ELIMINATE(3,6); ELIMINATE(4,5); ELIMINATE(5,3);
    }
    for(W i=0;i<WIDTH;++i) if(allowed[i]) {
        U a=30*(base+i);
        if(allowed[i]&1) take(a+1);
        if(allowed[i]&2) take(a+7);
        if(allowed[i]&4) take(a+19);
    }
}

int main(void) {
    REQUIRE(scanf("%llu",&length)==1 && length>=100 && length<=10000000000000ULL);
    REQUIRE((U)PREFIX*PREFIX>2*length && PREFIX/2>4472140);
    endpoint=100;
    setup();
    for(U i=WIDTH;30*i<length;i+=WIDTH) block(i);
    while(endpoint<=length) snapshot();
    return 0;
}

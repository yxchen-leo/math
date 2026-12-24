/*
 * A second, sufficient-only cover. No prime-power recursion.
 * cc -std=c11 -O3 verify_cover.c -o verify_cover
 * Default inclusive upper limit 10000000000. Uses about 1.25 GB there.
 */
#include <stdint.h>
#include <stddef.h>
#ifdef SMALL_CRT
extern int printf(const char *, ...);
extern unsigned long long strtoull(const char *, char **, int);
extern void *calloc(size_t,size_t);
extern void free(void *);
extern void exit(int);
#else
#include <stdlib.h>
#include <stdio.h>
#endif

typedef unsigned long long Wide;
#define CAP 240000U
#define MAX 10000000000ULL

/* If divisors through d cover [0,k], the next divisor e extends this
   interval through k+e whenever e<=k+1. Store only the certified prefix.
   Even when it ends before sigma(v), scaling a representation of b<=v
   by t separates it from any remainder below t. */
static unsigned int covered[CAP+1];

static void prefixes(unsigned int end) {
    for (unsigned int e=1;e<=end;e++)
        for (unsigned int v=e;v<=end;v+=e)
            if (covered[v]+1>=e) covered[v]+=e;
}

/* Bits run DOWN from n=upper, so a polygonal term is an addition to
   the bit index. The two extra words at the bottom are zero. */
static uint64_t *marked;
static void include(Wide upper,Wide m) {
    Wide i=upper-m;
    marked[i>>6]|=UINT64_C(1)<<(i&63);
}
static void certify(Wide upper) {
    unsigned int end=upper<CAP?(unsigned int)upper:CAP;
    prefixes(end);
    for (unsigned int v=1;v<=end;v++) if (covered[v]>=v) {
        Wide top=(Wide)v*(1+covered[v]);
        if (top>upper) top=upper;
        for (Wide m=v; m<=top; m+=v) include(upper,m);
    }
}
static int scan(Wide upper,unsigned int sides) {
    Wide survivors=0;
    for (Wide k=0; k<upper; k+=64) {
        uint64_t unknown=UINT64_MAX;
        if (upper-k<64) unknown=(UINT64_C(1)<<(upper-k))-1;
        Wide offset=k;
        Wide delta=1;
        /* First differences are 1, 1+(s-2), 1+2(s-2), ... */
        while (unknown && offset<upper) {
            Wide word=offset/64;
            unsigned int pos=(unsigned int)(offset%64);
            unknown &= ~(marked[word]>>pos);
            if (pos) unknown &= ~(marked[word+1]<<(64-pos));
            offset+=delta;
            delta+=sides-2;
        }
        if (unknown) {
            for (int j=0;j<64;j++) if ((unknown>>j)&1) {
                ++survivors;
                if (survivors>1000000) return 1;
                printf("%u,%llu\n",sides,upper-(k+j));
            }
        }
    }
    return 0;
}
int main(int argc,char **argv) {
    char *end=NULL;
    Wide upper=argc==2?strtoull(argv[1],&end,10):MAX;
    if (argc>2||upper<1||upper>MAX||(end&&*end)||sizeof(size_t)<8) return 2;
    marked=calloc(upper/64+3,sizeof(uint64_t));
    if (!marked) return 3;
    certify(upper);
    printf("s,n\n");
    const unsigned int cases[]={18,17,15,14,13,11,10,9,8,7,6,5};
    for (unsigned int h=0;h<12;h++) if (scan(upper,cases[h])) return 4;
    free(marked);
#ifndef SMALL_CRT
    if (ferror(stdout)) return 5;
#endif
    return 0;
}

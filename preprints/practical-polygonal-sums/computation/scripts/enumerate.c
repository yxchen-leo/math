/*
 * Recompute and extend the six pairs of rows in Somu & Tran, Table 1.
 * An independent test of the inputs, separate from the analytic proof.
 * Compile as C11, for example cc -O3 -std=c11 enumerate.c -o enumerate
 * Default inclusive upper limit 100000000, maximum 10000000000. Output is CSV.
 */
#include <stdint.h>
#include <stddef.h>
#ifdef SMALL_CRT
extern int printf(const char *, ...);
extern int puts(const char *);
extern void *calloc(size_t,size_t);
extern void free(void *);
extern unsigned long long strtoull(const char *, char **, int);
extern void exit(int);
#define LOG(...) printf("# " __VA_ARGS__)
#else
#include <stdlib.h>
#include <stdio.h>
#define LOG(...) fprintf(stderr,__VA_ARGS__)
#endif

#define ROOT_MAX 500000u
static uint32_t primes[ROOT_MAX+2], nprime;
static unsigned char composite[ROOT_MAX+1];
static uint64_t *bits;
static uint64_t limit, count;

static void fail(const char *msg) {
    LOG("%s\n",msg);
    exit(1);
}
static void sieve(void) {
    for (uint32_t i=2; i<=ROOT_MAX; i++) {
        if (composite[i]) continue;
        primes[nprime++]=i;
        if (i<=ROOT_MAX/i)
            for (uint32_t j=i*i; j<=ROOT_MAX; j+=i) composite[j]=1;
    }
    primes[nprime]=UINT32_MAX;
}
/* Each practical integer has a unique increasing chain of prime powers.
 * At a prefix v, each possible next p satisfies p <= min(sigma+1,N/v).
 * At N<=10^10 this minimum is below 500000. Verify it at run time.
 */
static void generate(uint64_t v, uint64_t sigma, uint32_t begin) {
    const uint64_t key=UINT64_C(1)<<(v%64);
    if (bits[v/64]&key) fail("nonunique generation");
    bits[v/64]|=key;
    ++count;
    uint64_t upper=limit/v;
    if ((uint64_t)upper>sigma+1) upper=sigma+1;
    if (upper>ROOT_MAX) fail("prime sieve too short");
    for (uint32_t i=begin; primes[i]<=upper; ++i) {
        const uint32_t p=primes[i];
        uint64_t w=v;
        uint64_t sum=sigma;
        do {
            w*=p;
            sum=sum*p+sigma;
            generate(w,sum,i+1);
        } while (w<=limit/p);
    }
}
static uint64_t mask_at(int64_t first) {
    if (first<=-64) return 0;
    if (first<0) return bits[0]<<(-first);
    size_t i=(size_t)first/64, shift=(size_t)first%64;
    return (bits[i]>>shift) | (shift ? bits[i+1]<<(64-shift):0);
}
static void scan(uint32_t s) {
    static uint64_t poly[100000];
    uint32_t len=1;
    uint64_t doc=0, last=0;
    poly[0]=0;
    for (uint32_t k=1; ; ++k) {
        uint64_t P=(uint64_t)(s-2)*k*(k-1)/2+k;
        if (P>limit) break;
        if (len>=100000) fail("array too short");
        poly[len++]=P;
    }
    for (uint64_t block=0; block<=limit; block+=64) {
        uint64_t missing=UINT64_MAX;
        if (!block) missing^=1;
        if (limit-block<63) missing&=(UINT64_C(1)<<(limit-block+1))-1;
        for (uint32_t j=0; j<len && missing && poly[j]<=block+63; ++j) {
            missing &= ~mask_at((int64_t)block-(int64_t)poly[j]);
        }
        if (!missing) continue;
        for (unsigned j=0; j<64; ++j) if ((missing>>j)&1) {
            ++doc; last=block+j;
            printf("%u,%llu\n",s,(unsigned long long)last);
        }
    }
    LOG("s=%u exceptions=%llu maximum=%llu\n",s,(unsigned long long)doc,(unsigned long long)last);
}
int main(int argc,char **argv) {
    char *end=NULL;
    unsigned long long n=argc==2?strtoull(argv[1],&end,10):100000000ULL;
    if (argc>2||n<1||n>10000000000ULL||(end&&*end)) fail("usage: enumerate [1..10000000000]");
    if (sizeof(size_t)<8) fail("requires a 64-bit platform");
    limit=n;
    bits=calloc(limit/64+2,sizeof *bits);
    if (!bits) fail("allocation failed");
    sieve();
    generate(1,1,0);
    LOG("limit=%llu practical=%llu\n",(unsigned long long)limit,(unsigned long long)count);
    puts("s,n");
    for (uint32_t s=5; s<=18; ++s) if (s%12!=0&&s%12!=4) scan(s);
    free(bits);
#ifndef SMALL_CRT
    if (ferror(stdout)) fail("write error");
#endif
    return 0;
}

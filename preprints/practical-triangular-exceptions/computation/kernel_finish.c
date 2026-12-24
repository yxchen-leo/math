/* Verify the residual cofactors of kernel_cover.c. See the mathematical
   explanation for the distinction between a uniform band and a witness.
   Input on stdin: the count and then the strictly increasing list of r. */
#include <stdint.h>
#include <stddef.h>
#ifdef SMALL_CRT
extern int printf(const char *, ...);
extern int getchar(void);
extern unsigned long long strtoull(const char *,char **,int);
extern void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#endif

typedef unsigned long long U;
enum { SIEVE=500000, MAXP=4093, H=2048 };
static unsigned primes[50000], np;
static unsigned char composite[SIEVE+1];
static unsigned char good[MAXP+1][MAXP+1];
static unsigned reach[H+1], filled;
static U W, bottom, top, step;
static U total, openRows, direct, maxK, sumK;

static void fail(const char *why) {
    printf("ERROR %s\n",why);
    exit(1);
}
static U read_nat(void) {
    int ch;
    do ch=getchar(); while (ch==' '||ch=='\r'||ch=='\n'||ch=='\t');
    if (ch<'0'||ch>'9') fail("number");
    U n=0;
    do {
        n=n*10+ch-'0';
        if (n>(1ULL<<52)) fail("input range");
        ch=getchar();
    } while (ch>='0'&&ch<='9');
    if (ch!=-1&&ch!=' '&&ch!='\r'&&ch!='\n'&&ch!='\t') fail("separator");
    return n;
}
static void sieve(void) {
    for (unsigned i=2;i<=SIEVE;i++) if (!composite[i]) {
        if (np>=50000) fail("prime table");
        primes[np++]=i;
        if (i<=SIEVE/i)
            for (unsigned k=i*i;k<=SIEVE;k+=i) composite[k]=1;
        if (i<=MAXP) for (unsigned a=1;a<i;a++) good[i][a*a%i]=1;
    }
}
static void row(U u,U sigma,U sum,U bmin) {
    U b=1;
    while (b<bmin || b*u<W/4) b*=2;
    for (;b*u<=4*W;b*=2) {
        U M=b*u;
        U G=sum*2>=u ? M/2 : b*(u-sum);
        U l=2*G*G, h=M*(2*b-1)*sigma;
        if (l>=top||h<=bottom||h<=l) continue;
        unsigned i=l<=bottom?0:(unsigned)((l-bottom+step-1)/step);
        unsigned j=h>=top?H:(unsigned)((h-bottom)/step);
        if (i>=j) continue;
        if (reach[i]<j) reach[i]=j;
        if (i<=filled && j>filled) {
            for (unsigned v=filled+1;v<=j;v++) if (reach[v]>j) j=reach[v];
            filled=j;
        }
    }
}
static void try_support(const unsigned *q,const unsigned *split,unsigned k) {
    U u=1,s=1,z=0,b=2;
    for (unsigned j=0;j<k;j++) {
        U p=q[j];
        while ((2*b-1)*s+1<p) b*=2;
        if (u*p*b>4*W) return;
        z=z*p+u*split[j];
        u*=p;
        s*=1+p;
    }
    row(u,s,z,b);
}
static int extra(U r) {
    for (unsigned i=0;i<=H;i++) reach[i]=0;
    filled=0;
    unsigned v[MAXP],ok[MAXP],n=0;
    /* Increasing distinct primes. A zero of r is allowed, but then
       contributes no gap saving and occurs only to the first power. */
    for (unsigned i=1;i<np;i++) {
        unsigned p=primes[i];
        if (p>MAXP || (U)p*p>W) break;
        unsigned w=(unsigned)(r%p);
        if (w&&!good[p][w]) continue;
        v[n]=p; ok[n]=(w!=0);
        try_support(v+n,ok+n,1);
        if (filled==H) return 1;
        for (unsigned j=0;j<n;j++) {
            unsigned duo[]={v[j],p}, seg[]={ok[j],ok[n]};
            try_support(duo,seg,2);
            if (filled==H) return 1;
            for (unsigned h=0;h<j && h<8;h++) {
                if ((U)v[h]*v[j]*p*((v[h]+1)/2)>4*W) break;
                unsigned tri[]={v[h],v[j],p}, flip[]={ok[h],ok[j],ok[n]};
                try_support(tri,flip,3);
                if (filled==H) return 1;
            }
        }
        n++;
    }
    return 0;
}

/* A sufficient witness found by adjoining primes to a practical
   prefix, then applying the multiplier lemma once to the quotient. */
static int practical(U v) {
    U s=1;
    for (unsigned i=0;v>s+1;i++) {
        if (i>=np) return 0;
        U p=primes[i];
        if (p>s+1 || p*p>v) return 0;
        if (v%p) continue;
        U t=1;
        do {
            t=t*p+1;
            v/=p;
        } while (v%p==0);
        s*=t;
    }
    return 1;
}

static U first_ge(U r,U x) {
    U lo=0,hi=8*W+1;
    while (lo+1<hi) {
        U m=(hi+lo)/2;
        if (m*m < (x+r-1)/r) lo=m;
        else hi=m;
    }
    return hi;
}
static void finish(U r) {
    if (extra(r)) return;
    openRows++;
    printf("open %llu\n",r);
    /* This block is needed only for r < 32W, and only for t^2>W.
       Larger r in the final scan must be certified uniformly. */
    if (r>=32*W) return;
    unsigned j=0;
    for (unsigned i=0;i<H;i++) {
        if (j<reach[i]) j=reach[i];
        reach[i]=(i<j);
    }
    U u=first_ge(r,8*bottom+1);
    if (u%2==0) u++;
    U hi=first_ge(r,8*top+1);
    for (U t=u;t<hi;t+=2) {
        if (t*t<=W) continue;
        U d=t*t*r, n=(d-1)/8;
        if (8*n+1!=d || n<bottom || n>=top) fail("interval");
        if (reach[(n-bottom)/step]) continue;
        U k=0;
        for (;;) {
            U h=k? k*(2*k-1):0;
            if (h>=n || k>100000) fail("no witness");
            if (practical(n-h)) break;
            k++;
        }
        direct++;
        if (k>maxK) maxK=k;
        sumK+=k;
    }
}
int main(int argc,char **argv) {
    if (argc!=2) fail("usage");
    char *end=NULL;
    U e=strtoull(argv[1],&end,10);
    if (*end||e<16||e>26||sizeof(size_t)<8) fail("range");
    W=1ULL<<e;
    bottom=2*W*W;top=8*W*W;step=(top-bottom)/H;
    sieve();
    U n=read_nat(),prev=0;
    for (total=0;total<n;total++) {
        U r=read_nat();
        if (r<=prev || r%8!=1) fail("bad input");
        prev=r;
        finish(r);
    }
    printf("# e=%llu tested=%llu open=%llu direct=%llu maxk=%llu sumk=%llu\n",
           e,total,openRows,direct,maxK,sumK);
#ifndef SMALL_CRT
    if (ferror(stdout)||ferror(stdin)) return 5;
#endif
    return 0;
}

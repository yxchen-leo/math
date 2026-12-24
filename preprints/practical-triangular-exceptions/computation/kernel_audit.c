/* Independent scanner for A373443.  The input is a list of masks and
   256-bit coverage vectors from replay_kernels.py.  Exact 53-bit
   signatures are stored and compared even on hash collisions.
   The first 18 coordinates use the subset zeta transform.
   Residues are tested by Euler's criterion on r, including table
   arguments r (not the index of r in its progression). */
#include <stddef.h>
#include <stdint.h>
#ifdef SMALL_CRT
extern int printf(const char *, ...);
extern int getchar(void);
extern void exit(int);
extern unsigned long long strtoull(const char *, char **, int);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
typedef unsigned long long Z;
typedef struct { Z a[4]; } Vector;
enum { H=18, N=53, CAP=1048576 };
static const unsigned prime[N]={3,5,7,11,13,17,19,23,29,31,37,41,43,
  47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,
  137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,
  227,229,233,239,241,251};
static Vector small[1u<<H];
static unsigned char pass[1u<<H];
static struct {Z key; Vector v;} big[CAP];
static void stop(void) {printf("ERROR\n");exit(2);}
static Z input(void) {
    int c=getchar();
    while(c==' '||c=='\r'||c=='\t'||c=='\n')c=getchar();
    if(c<'0'||c>'9')stop();
    Z v=0;
    do {
        unsigned digit=(unsigned)(c-'0');
        if(v>(UINT64_MAX-digit)/10)stop();
        v=10*v+digit;
        c=getchar();
    } while(c>='0'&&c<='9');
    return v;
}
static int all(Vector z) {
    return (z.a[0]&z.a[1]&z.a[2]&z.a[3])==UINT64_MAX;
}
static void merge(Vector *z, Vector y) {
    for(int i=0;i<4;i++) z->a[i]|=y.a[i];
}
static unsigned slot(Z z) {
    /* Intentional multiplication modulo 2^64 for hashing only. */
    unsigned k=(unsigned)((z*11400714819323198485ULL)>>44);
    while(big[k].key && big[k].key!=z) k=(k+1)%CAP;
    return k;
}
static void prepare(void) {
    Z rows=input();
    if(rows>=CAP/2)stop();
    for(Z j=0;j<rows;j++) {
        Z k=input();Vector v;
        if(!k||k>=(1ULL<<N))stop();
        for(unsigned z=0;z<4;z++) v.a[z]=input();
        if(k<(1ULL<<H))merge(small+k,v);
        else {
            unsigned z=slot(k);
            big[z].key=k;
            merge(&big[z].v,v);
        }
    }
    for(unsigned b=1;b<(1u<<H);b*=2)
        for(unsigned i=0;i<(1u<<H);i++) if(i&b)merge(small+i,small[i^b]);
    for(unsigned i=0;i<(1u<<H);i++)pass[i]=(unsigned char)all(small[i]);
}
static unsigned test(unsigned x,unsigned p) {
    unsigned y=1;
    for(unsigned t=(p-1)/2;t;t>>=1){
        if(t&1)y=y*x%p;
        x=x*x%p;
    }
    return y==1;
}
static unsigned char is_split[N][251];
static unsigned a[1155],b[4199],c[20677],d[65231],e[146969],f[4087];
static void masks(unsigned *v,unsigned period,unsigned start,unsigned end){
    unsigned n=1;
    for(unsigned i=start;i<end;i++)n*=prime[i];
    if(n!=period)stop();
    for(unsigned i=0;i<period;i++)
        for(unsigned j=start;j<end;j++)v[i]+=is_split[j][i%prime[j]]<<j;
}
static void setup(void) {
    for(unsigned j=0;j<N;j++)for(unsigned i=0;i<prime[j];i++)is_split[j][i]=(unsigned char)test(i,prime[j]);
    masks(a,1155,0,4);masks(b,4199,4,7);masks(c,20677,7,10);
    masks(d,65231,10,13);masks(e,146969,13,16);masks(f,4087,16,18);
}
static int more(Z r,unsigned x){
    Vector z=small[x];Z l[N];unsigned count=0;
    for(unsigned p=0;p<H;p++)if(x&(1u<<p))l[count++]=1ULL<<p;
    for(unsigned p=H;p<N;p++)if(is_split[p][r%prime[p]]) {
        Z v=1ULL<<p;
        merge(&z,big[slot(v)].v);
        for(unsigned j=0;j<count;j++){
            Z w=v|l[j]; merge(&z,big[slot(w)].v);
            for(unsigned k=0;k<j;k++) {
                Z y=w|l[k];merge(&z,big[slot(y)].v);
                for(unsigned h=0;h<k;h++)merge(&z,big[slot(y|l[h])].v);
            }
            if(all(z))return 1;
        }
        if(all(z))return 1;
        l[count++]=v;
    }
    return 0;
}
int main(int argc,char **argv){
    if(argc!=2)stop();
    char *s=NULL;Z bound=strtoull(argv[1],&s,10);
    if(!bound||*s||bound>(1ULL<<51))stop();
    prepare();setup();
    Z trial=0,left=0,aux=0;
    for(Z r=1;r<bound;r+=8){
        trial++;
        unsigned x=a[r%1155]+b[r%4199]+c[r%20677]+d[r%65231]+e[r%146969]+f[r%4087];
        if(pass[x])continue;
        aux++;
        if(!more(r,x)){printf("%llu\n",r);left++;}
    }
    printf("# tested=%llu slow=%llu unresolved=%llu\n",trial,aux,left);
#ifndef SMALL_CRT
    if(ferror(stdout)||ferror(stdin))return 3;
#endif
    return 0;
}

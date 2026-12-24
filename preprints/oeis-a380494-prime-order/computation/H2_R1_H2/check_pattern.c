/* Independent count for the modular condition in section 8.
   This scans each candidate divisor once. The map records the first
   exponent of every residue in the orbit of 1 under multiplication by 10.
   A normal C compiler can build it with cc -O3 check_pattern.c -o check_pattern */
#ifdef NOCRT
int __stdcall DllMainCRTStartup(void *m, unsigned r, void *x) { return 1; }
void *memset(void *p,int v,unsigned long long n) {
    for(unsigned long long i=0;i<n;i++)((volatile unsigned char *)p)[i]=v;
    return p;
}
#define EXPORT __declspec(dllexport)
#else
#include <stdio.h>
#define EXPORT
#endif
enum { MAXP = 1000000, MAXD = 500333, RADIUS = 666 };
static unsigned char composite[MAXP+3], hit[MAXP+1];
static int stamp[MAXD+1], exponent[MAXD+1], p10[MAXP/9+2];

EXPORT int recount(int *out) {
    for (int a=0;a<16;a++) out[a]=0;
    for (int x=0;x<=MAXD;x++) stamp[x]=0;
    for (int a=2;a*a<=MAXP+2;a++) {
        if (!composite[a])
            for (int b=a*a;b<=MAXP+2;b+=a) composite[b]=1;
    }
    for (int d=10;d<=MAXD;d+=9) {
        int lo=2*d-RADIUS, hi=2*d+RADIUS;
        if (lo<112) lo=112;
        if (hi>=MAXP) hi=MAXP-1;
        if (lo>hi) continue;
        int i=0, x=1;
        while (i<=hi/9 && stamp[x]!=d) {
            stamp[x]=d;
            exponent[x]=i;
            p10[i++]=x;
            x=x*10%d;
        }
        int start=stamp[x]==d?exponent[x]:0, period=i-start;
        for (int s=lo;s<=hi;s++) {
            if (composite[s+1] || hit[s+1]) continue;
            int diff=s-2*d;
            if (9*diff*diff>4*s) continue;
            int m=s/9,r=s%9;
            int z=p10[m<i?m:start+(m-start)%period];
            int v=((r+2)*z+d-1)%d;
            if (stamp[v]==d && exponent[v]<m) hit[s+1]=1;
        }
    }
    for (int p=113;p<MAXP;p++) if (!composite[p]) {
        int j=(p<1000?0:p<10000?4:p<100000?8:12);
        out[j]++;
        out[j+1]+=hit[p];
        out[j+2]+=!composite[p+2];
        out[j+3]+=!composite[p+2] && hit[p];
    }
    return 0;
}
#ifndef NOCRT
int main(void) {
    int out[16];
    recount(out);
    for(int j=0;j<16;j+=4)
        printf("%d %d %d %d\n",out[j],out[j+1],out[j+2],out[j+3]);
    return 0;
}
#endif

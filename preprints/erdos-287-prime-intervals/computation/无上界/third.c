/* A lower Darboux bound for the extra contribution from the third
   Buchstab step. All numerical operations are on signed integers.
   Compile with -O3; for a second run add -ftrapv (overflow traps). */
#if __has_include(<stdio.h>)
#include <stdio.h>
#include <stdlib.h>
#else
extern int printf(const char *, ...);
extern void exit(int);
#endif
typedef long long Z;
#define REQUIRE(e) do { if (!(e)) { printf("failed at line %d\n", __LINE__); exit(2); } } while (0)
#ifndef GRID
#define GRID 12000
#endif
#define P 10000000LL
#define J 8LL
#define R (GRID*1LL)
#define G (J*R)
#define T (3*G/5)
#define CUT (2*G/15)

static Z maxz(Z x, Z y) {return x>y?x:y;}
static Z minz(Z x, Z y) {return x<y?x:y;}
static Z up(Z a, Z b) {
    REQUIRE(a>=0 && b>0);
    return a/b+(a%b!=0);
}
static Z down(Z a, Z b) {
    REQUIRE(b>0);
    return a/b-(a%b<0);
}

/* Upper bound for P*log(x/y), x>=y>0, from the atanh series. */
static Z log_hi(Z x,Z y) {
    REQUIRE(x>=y && y>0);
    Z z=up((x-y)*P,x+y), zz=up(z*z,P);
    REQUIRE(zz<P);
    Z a=up(P*P,13*(P-zz));
    for (Z i=11;i>=1;i-=2) a=up(P,i)+up(zz*a,P);
    return up(2*z*a,P);
}
/* Minimum of the tent on [l,h], rounded down. */
static Z tent(Z l,Z h) {return minz((G+l)/2,G-up(3*h,2));}
static Z top(Z l,Z h) {
    if (l<=G/4 && h>=G/4) return 5*G/8;
    if (h<G/4) return up(G+h,2);
    return G-(3*l)/2;
}

/* Integrate the improvement at a fixed t,s box. Units of mass are 1/P.
   t,s and v are the left endpoints, tt,ss and vv the right endpoints. */
static Z box(Z t,Z s) {
    const Z tt=t+J,ss=s+J,a=t+s,aa=tt+ss;
    const int small=ss<=CUT;
    REQUIRE(small || s>=CUT);
    Z low=small?maxz(T,tent(a,aa)):T;
    Z high=small?maxz(T,top(a,aa)):T;
    Z oldhi=small?T:maxz(G-3*s,tt+3*ss);
    Z oldlo=small?T:maxz(G-3*ss,t+3*s);
    Z wmax=small?T-t-2*s:maxz(G-t-5*s,ss);
    Z dmin=small?T-aa:maxz(G-tt-4*ss,2*s);
    Z gap=minz(low-oldhi,high-oldlo);
    REQUIRE(gap>=0 && wmax>=s && dmin>0 && high>a);
    /* Phi(high level) - Phi(old), via log(1+x) >= 2x/(2+x). */
    Z bracket=(2*G*P)/(2*wmax+high-oldlo) - up(log_hi(wmax,s)*G,dmin);
    Z total=2*gap*maxz(bracket,0)/(high-a);
    Z hmin=(5*G/8-aa)/4,hmax=(5*G/8-a)/4;
    REQUIRE(hmax<=s);
    for (Z v=hmin/J*J;v<ss;v+=J) {
        Z vv=v+J;
        /* lower bound for the effective third level.
           The last term is a switch of sieve, not a distribution exponent. */
        Z d1=minz(tent(t+v,tt+vv),G-2*ss);
        Z d2=minz(tent(s+v,ss+vv),G-2*tt);
        Z d3=minz(minz(G-2*ss,G-ss-2*vv),
                   minz((2*G-2*tt+s+v)/3,(8*G+3*t)/14));
        Z e=maxz(maxz(d1,d2),maxz(d3,a+39*v/19));
        if (small) e=maxz(e,high); /* use a zero gain if the bound is below D */
        const Z diff=e-high;
        if (diff>=0 && (v<hmax || vv>s)) continue;
        Z z=diff>=0?a+v:aa+vv;
        Z r=diff>=0?vv:v;
        REQUIRE(e>z && high>z && r>0);
        Z den=r*(high-z)*(e-z);
        Z num=2*diff*G*J*P;
        total+=down(num,den);
    }
    return maxz(total,0)*G*G/(tt*ss);
}
int main(void) {
    REQUIRE(R%600==0 && R>=1200 && R<=30000);
    Z val=0,part[2]={0,0},cells=0;
    for (Z t=23*G/200;t+J<=G/5;t+=J)
        for (Z s=17*G/200;s+J<=t;s+=J) {
            if (t+J+3*(s+J)>T || t+5*s<5*G/8) continue;
            Z x=box(t,s);
            ++cells;
            val+=x;
            part[s>=CUT]+=x;
        }
    REQUIRE(val==part[0]+part[1]);
    printf("grid %lld cells %lld low %lld high %lld lower %lld / %lld\n",
           R,cells,part[0],part[1],val,P*R*R);
    return 0;
}

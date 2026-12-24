/* Two downward bounds. All scales are integers.
   First lower sieve: two prefix primes plus a third variable.
   Switched upper sieve: one prefix prime plus a second variable.
   Every ceiling/floor of the integrals in this file is directed. */
#if __has_include(<stdio.h>)
#include <stdio.h>
#include <stdlib.h>
#else
extern int printf(const char *, ...);
extern void exit(int);
#endif
typedef long long Z;
#define CHECK(x) do{if(!(x)){printf("Failure line %d\n",__LINE__);exit(1);}}while(0)
#ifndef GRID
#define GRID 6000
#endif
#define J 12LL
#define G (GRID*J)
#define T (3*G/5)
#define P 20000000LL
#define B (10000*P)
#define H 50000LL
static Z L[5*H+1];
static Z low(Z a,Z b){return a<b?a:b;}
static Z high(Z a,Z b){return a>b?a:b;}
static Z ceil0(Z a,Z b){return a/b+(a%b!=0);}
static Z floor0(Z a,Z b){return a/b-(a%b<0);}

/* L[i] <= B exp(-gamma) F(i/H) <= L[i]+20. */
static void fill(void){
    Z c[49]={0},r=0;
    for(int n=2;n<=48;n++){
        if(n%2==0)r+=2*B/(n-1);
        c[n]=r/n;
    }
    for(Z i=1;i<=5*H;i++){
        Z t=0;
        if(i>3*H)
            for(int n=48;n>0;n--)t=(t+c[n])*(i-3*H)/(i-H);
        L[i]=2*H*(B+t)/i;
        if(i>1)CHECK(L[i]<=L[i-1]+20);
    }
}
/* 0 <= log(a/b) - result/B <= 50/B in the specified range. */
static Z lg(Z a,Z b){
    CHECK(b<=a && a<=2*b && b>0);
    Z n=a-b,d=a+b,s=0;
    for(int i=31;i>0;i-=2) s=2*B/i+((s*n/d)*n/d);
    return s*n/d;
}
static Z base_lo(Z t,Z s){
    if(s<2*G/15)return 0;
    Z u=T-t-s-2*J,w=u-s-J;
    Z q=(w>=s+J?lg(w,s+J):-lg(s+J,w)-50);
    Z v=floor0(2*G*q,10000*u);
    if(t+6*s<G){
        Z d=G-t-4*s;
        v-=ceil0(2*G*(lg(d-s,s)+50),10000*d);
    }
    return v;
}
static Z tent(Z a,Z b){return low((G+a)/2,G-ceil0(3*b,2));}
/* One selected member x, unselected initial list of W-cost skip.
   p is the sum of the prescribed factors. */
static Z grow(Z x,Z p,Z skip,Z v){
    Z last=(8*G+3*(x?x-J:0))/14; /* this bound increases with x */
    Z take=low((2*G+p-3*x)/3,high(last,(5*G+p)/9));
    if(v>0) take=high(take,low((2*G-3*x-3*v)/2,last));
    return low(G-skip,take);
}
/* A lower bound for F0(x)-F0(x+increment), at x <= xhi.
   Here F0 is the normalized, decreasing, convex upper sieve function. */
static Z small_gain(Z xnum,Z rinc,Z v){
    if(rinc<=0 || xnum>=5*v)return 0;
    Z x=ceil0(xnum*H,v);
    Z y=low(5*H,x+rinc*H/(v+J));
    CHECK(0<x && x<=y && y<=5*H);
    return high(0,L[x]-L[y]-20);
}
static Z improved(Z t,Z s,Z v){
    Z tt=t+J,ss=s+J,vv=v+J, p=t+s+v;
    Z e=G/2;
    if(ss<=2*G/15 || ss+vv<=4*G/15)e=T;
    e=high(e,tent(p,p+3*J));
    e=high(e,tent(t+s,tt+ss));
    e=high(e,low(tent(t+v,tt+vv),G-2*ss));
    e=high(e,low(tent(s+v,ss+vv),G-2*tt));
    e=high(e,grow(tt,p,high(2*ss,ss+2*vv),vv));
    e=high(e,grow(ss,p,high(2*tt,tt+2*vv),vv));
    e=high(e,grow(vv,p,high(2*tt,tt+2*ss),vv));
    e=high(e,grow(0,p,high(2*tt,high(tt+2*ss,tt+ss+2*vv)),vv));
    return high(e,t+s+39*v/19);
}
static Z box(Z t,Z s){
    Z a=t+s,aa=a+2*J,ss=s+J;
    Z h=T-a;
    if(h>6*s)return 0;
    Z val=base_lo(t,s);
    for(Z v=(h-2*J)/(6*J)*J;v<ss;v+=J){
        Z vv=v+J;
        Z e=improved(t,s,v);
        if(e>=T && (6*v<h || vv>s))continue;
        if(e==T)continue;
        if(high(e,T)<=a+4*v){
            Z z=e>T?a+v:aa+vv;
            Z r=e>T?vv:v;
            CHECK(e>z && T>z);
            val+=floor0(2*(e-T)*G*J*P,r*(T-z)*(e-z));
        }else{
            CHECK(e>=T);
            Z d=small_gain(h-v,e-T,v);
            val+=d*G*J/(10000*vv*vv);
        }
    }
    return high(0,val)*G*G/((t+J)*ss);
}
static Z upper(Z t,Z s){
    Z tt=t+J,ss=s+J,p=t+s;
    Z e=tent(p,p+2*J);
    e=high(e,grow(tt,p,2*ss,ss));
    e=high(e,grow(ss,p,2*tt,ss));
    e=high(e,grow(0,p,high(2*tt,tt+2*ss),ss));
    if(e<=T)return 0;
    Z d=small_gain(T-p,e-T,s);
    return d*G/(10000*tt)*G/ss*G/ss;
}
int main(void){
    CHECK(GRID>=1200 && GRID<=18000 && GRID%600==0);
    fill();
    Z total=0,lo=0,hi=0,tail=0,u=0;
    for(Z t=9*G/100;t+J<=G/5;t+=J){
        for(Z s=3*G/50;s+J<=low(t,4*G/25);s+=J){
            Z x=box(t,s);
            total+=x;
            if(s+J<=2*G/15)lo+=x;
            else if(t+3*s>=T)tail+=x;
            else hi+=x;
        }
        for(Z s=G/20;s+J<=t;s+=J)u+=upper(t,s);
    }
    CHECK(total==lo+hi+tail);
    printf("grid %d normalization %lld lower %lld pieces %lld %lld %lld upper %lld\n",
            GRID,P*GRID*GRID,total,lo,hi,tail,u);
    return 0;
}

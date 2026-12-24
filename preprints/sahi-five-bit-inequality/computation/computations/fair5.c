/* Verify all signed cycle inequalities on five independently biased bits.
   Read the output of fairgen.py on stdin. Requires C99 and unsigned __int128. */
#ifdef LEAN_BUNDLED
extern int printf(const char *, ...);
extern int scanf(const char *, ...);
extern int fflush(void *);
#else
#include <stdio.h>
#endif

typedef unsigned long long Z;
typedef unsigned __int128 Wide;
static const Z P=2305843009213693951ULL;
static Z add(Z a,Z b) { a+=b; return a>=P ? a-P : a; }
static Z neg(Z a) { return a?P-a:0; }
static Z mul(Z a,Z b){
    Wide s=(Wide)a*b;
    return add((Z)s&P,(Z)(s>>61));
}
static Z inv(Z a){
    Z ans=1,t=P-2;
    for(;t;t>>=1,a=mul(a,a))if(t&1)ans=mul(ans,a);
    return ans;
}
static int pop[1024],fac[11],vis[32],deg[5],n,B;
static int bit(int i){return 1<<i;}
static Z basis[7][7][7],grid[16807];
static void setup(void){
    for(int i=1;i<1024;i++)pop[i]=pop[i/2]+(i&1);
    fac[0]=1;
    for(int i=1;i<=10;i++)fac[i]=i*fac[i-1];
    /* Lagrange basis for evaluation at 0,1,...,d, after homogeneous substitution. */
    for(int d=0;d<=6;d++)for(int i=0;i<=d;i++){
        Z *v=basis[d][i];
        v[0]=1;
        for(int j=0;j<=d;j++)if(j!=i){
            Z t=inv(add(i,neg(j))),a=mul(neg(j),t),b=mul(add(1,neg(j)),t);
            for(int k=d;k>0;k--)v[k]=add(mul(a,v[k]),mul(b,v[k-1]));
            v[0]=mul(a,v[0]);
        }
    }
}
static Z mu[1024],E[1024],H[1024];
static Z evaluate(int id){
    Z q[32]={1};
    for(int i=0;i<5;i++){
        Z t=id%(deg[i]+1);
        id/=deg[i]+1;
        for(int j=0;j<bit(i);j++){
            q[j+bit(i)]=mul(q[j],t);
            q[j]=mul(q[j],add(1,neg(t)));
        }
    }
    /* Upper zeta transform on the hit labels gives all joint moments. */
    for(int x=0;x<B;x++)mu[x]=0;
    for(int x=0;x<32;x++)mu[vis[x]]=add(mu[vis[x]],q[x]);
    for(int step=1;step<B;step*=2)
        for(int i=0;i<B;i+=2*step)for(int j=i;j<i+step;j++)mu[j]=add(mu[j],mu[j+step]);
    for(int x=1;x<B;x++)H[x]=mul(mu[x],fac[pop[x]-1]);
    /* Choose the cycle containing the highest numbered element.
       Only subproblems omitting the last element are needed. */
    E[0]=P-1;
    for(int hi=1;hi<B;hi*=2){
        int start=hi==B/2?B-1:hi;
        for(int s=start;s<2*hi;s++){
            Z v=H[s];
            int rest=s-hi;
            for(int t=rest;t;t=(t-1)&rest)v=add(v,neg(mul(E[t],H[s^t])));
            E[s]=v;
        }
    }
    return E[B-1];
}
static void interpolate(int size){
    int s=1;
    for(int i=0;i<5;i++){
        int d=deg[i],u=(d+1)*s;
        for(int j=0;j<size;j+=u)for(int k=j;k<j+s;k++){
            Z a[7]={0};
            for(int t=0;t<=d;t++){
                Z f=grid[k+t*s];
                for(int l=0;l<=d;l++)a[l]=add(a[l],mul(f,basis[d][t][l]));
            }
            for(int l=0;l<=d;l++)grid[k+l*s]=a[l];
        }
        s=u;
    }
}
static Z tested[11],bound[11],zeros[11],low[11];
static int cases[11],expanded[11];
static int check(void){
    int orbit;
    unsigned mask[10];
    B=bit(n);
    if(scanf("%d",&orbit)!=1 || orbit<1 || orbit>120)return 1;
    for(int i=0;i<5;i++)deg[i]=0;
    for(int x=0;x<32;x++)vis[x]=B-1;
    for(int j=0;j<n;j++){
        if(scanf("%u",&mask[j])!=1 || !mask[j])return 1;
        int touched=0;
        for(int t=1;t<32;t++)if(mask[j]&(1U<<t)){
            touched|=t;
            for(int x=0;x<32;x++)if((t&x)==t)vis[x]&=~bit(j);
        }
        for(int i=0;i<5;i++)if(touched&bit(i))deg[i]++;
    }
    Z max=fac[n];int len=1;
    for(int i=0;i<5;i++){
        int d=deg[i];
        if(d>6)return 2;
        max*=fac[d]/(fac[d/2]*fac[d-d/2]);len*=d+1;
    }
    if(max>P/2 || len>16807)return 2;
    if(max>bound[n])bound[n]=max;
    for(int j=0;j<len;j++)grid[j]=evaluate(j);
    interpolate(len);
    for(int i=0;i<len;i++){
        Z v=grid[i];
        if(v>max){
            printf("FAIL n=%d index=%d value modulo P=%llu\n",n,i,v);
            for(int j=0;j<n;j++)printf(" %u",mask[j]);
            printf("\n");
            return 3;
        }
        if(!v)zeros[n]++;
        else if(v<low[n])low[n]=v;
    }
    tested[n]+=len;cases[n]++;expanded[n]+=orbit;
    return 0;
}
int main(void){
    setup();
    int expected[11]={0,0,0,528800,703905,436266,140834,24710,2335,110,2};
    for(int j=3;j<=10;j++)low[j]=P;
    while(1){
        if(scanf("%d",&n)!=1)return 4;
        if(n==0)break;
        if(n<3 || n>10)return 4;
        int e=check();
        if(e)return e;
        if(cases[n]==1){printf("starting n=%d\n",n);fflush(0);}
    }
    for(int j=3;j<=10;j++){
        if(expected[j]!=expanded[j])return 5;
        printf("PASS n=%d orbits=%d expanded=%d tested=%llu zeros=%llu min_positive=%llu magnitude_bound=%llu\n",
            j,cases[j],expanded[j],tested[j],zeros[j],low[j],bound[j]);
    }
    return 0;
}
/* Integer verifier for the five-function rectangle complement inequality.
   C99. Compile e.g. cc -std=c99 -O3 sahicheck.c -o sahicheck
   Enumerate partitions of each set I and the nontrivial Bernstein indices.
   This is an arithmetic check, not a formalization in a proof assistant. */
#ifdef LEAN_BUNDLED
extern int printf(const char *,...);
extern int fflush(void *);
#else
#include <stdio.h>
#endif
typedef long long Z;
static int n,top,np,ns,nt,ng;
static int pop[1024],fac[6]={1,1,2,6,24,120},binom[6][6];
static int b[6],pre[16],pair[11],ix[32],perm[5],per[120][16],h[16];
static Z reps,full,zeroes,minpos;
typedef struct {
    Z a;
    int r,radix[16],exclude,twice;
} Term;
static Term terms[197];
static int bit(int i){return 1<<i;}
static int hits(int D,int r){
    int t=0;
    for(int k=0;k<r;k++)t+=(D&b[k])!=0;
    return t;
}
static void partitions(int i,int j,int r){
    if(i==n){
        if(j<2)return;
        Term *p=terms+nt++;
        p->r=r;
        p->a=fac[n-2]/fac[j-2]*(((j-r)&1)?1:-1);
        for(int k=0;k<r;k++)p->a*=fac[pop[b[k]]-1];
        for(int k=0;k<ns;k++)p->radix[k]=pop[pre[k]]-hits(pre[k],r);
        p->exclude=p->twice=0;
        for(int k=0;k<ng;k++){
            int t=hits(pair[k],r);
            if(t==2)p->exclude|=bit(k);
            if(t==0)p->twice|=bit(k);
        }
        return;
    }
    partitions(i+1,j,r);
    for(int k=0;k<=r;k++){
        b[k]|=bit(i);
        partitions(i+1,j+1,r+(k==r));
        b[k]^=bit(i);
    }
}
static void permutations(int i,int used){
    if(i==n){
        for(int j=0;j<ns;j++){
            int t=0;
            for(int k=0;k<n;k++)if(pre[j]&bit(k))t|=bit(perm[k]);
            per[np][j]=ix[t];
        }
        np++;
        return;
    }
    for(int k=0;k<n;k++)if(!(used&bit(k))){
        perm[i]=k;
        permutations(i+1,used|bit(k));
    }
}
/* If the first already determined difference gives a smaller image,
   reject. At full depth this also counts the stabilizer exactly. */
static int stable(int s){
    int st=0;
    for(int i=0;i<np;i++){
        int j=0;
        for(;j<s;j++){
            int t=per[i][j];
            if(t>=s || h[j]<h[t])break;
            if(h[j]>h[t])return 0;
        }
        st+=j==s;
    }
    return st;
}
static Z sum[6][1024],weight[17][197];
static int finish(int orbit){
    reps++;
    int B=bit(ng);
    for(int r=1;r<=n;r++)for(int g=0;g<B;g++)sum[r][g]=0;
    for(int i=0;i<nt;i++){
        Z v=weight[ns][i];
        if(!v)continue;
        Term *p=terms+i;
        /* Each pair is either unused, hit once, or hit by two blocks.
           Its factor for h=1 is then 2, 1, or 0, respectively. */
        int avail=(B-1)^p->exclude;
        Z *a=sum[p->r];
        if(avail==B-1){
            int u=p->twice;
            for(int g=0;g<B;g++)a[g]+=v*bit(pop[g&u]);
        }else{
            for(int g=avail;;g=(g-1)&avail){
                a[g]+=v*bit(pop[g&p->twice]);
                if(g==0)break;
            }
        }
    }
    for(int z=0;z<n;z++)for(int g=0;g<B;g++){
        Z v=0;
        for(int r=1;r<=n;r++)v+=sum[r][g]*binom[n-r][z];
        if(v<0){
            printf("negative n=%d g=%d full=%d coefficient=%lld\n",n,g,z,v);
            for(int i=0;i<ns;i++)printf("h[%d]=%d ",pre[i],h[i]);
            printf("\n");
            return 0;
        }
        if(v==0)zeroes+=orbit;
        else if(v<minpos)minpos=v;
    }
    full+=(Z)n*B*orbit;
    return 1;
}
static int check(int s){
    int stabilizer=stable(s);
    if(!stabilizer)return 1;
    if(s==ns)return finish(np/stabilizer);
    for(int r=0;r<pop[pre[s]];r++){
        h[s]=r;
        for(int j=0;j<nt;j++)weight[s+1][j]=weight[s][j]*binom[terms[j].radix[s]][r];
        if(!check(s+1))return 0;
    }
    return 1;
}
int main(void){
    for(int a=1;a<1024;a++)pop[a]=pop[a/2]+(a&1);
    for(int i=0;i<=5;i++)for(int j=0;j<=i;j++)
        binom[i][j]=fac[i]/(fac[j]*fac[i-j]);
    for(n=2;n<=5;n++){
        top=bit(n)-1;
        nt=ns=ng=np=0;
        reps=full=zeroes=0;minpos=9000000000000000000LL;
        Z total=n,largest=1;
        for(int d=n-1;d>=2;d--)for(int x=1;x<top;x++)if(pop[x]==d){
            total*=d;
            if(d==2)pair[ng++]=x;
            else{ix[x]=ns;pre[ns++]=x;}
        }
        for(int x=1;x<=top;x++)if(pop[x]>=2)
            largest*=binom[pop[x]][pop[x]/2];
        permutations(0,0);
        partitions(0,0,0);
        int expected[6]={0,0,2,11,47,197};
        if(np!=fac[n] || nt!=expected[n])return 2;
        Z abs_sum=0;
        for(int j=0;j<nt;j++){
            Z v=weight[0][j]=terms[j].a;
            abs_sum+=v<0?-v:v;
        }
        if(abs_sum>960 || largest>4701849845760LL)return 3;
        if(!check(0))return 1;
        if(full!=total)return 4;
        printf("PASS n=%d terms=%d prefix_orbits=%lld tested=%lld covered=%lld zero=%lld min_positive=%lld\n",
            n,nt,reps,reps*n*bit(ng),full,zeroes,minpos);
        fflush(0);
    }
    return 0;
}

/* C99. Test the sign of Bernstein coefficients for a product of
   complements of upper boxes, with at most five boxes in total.
   No lookup table, random input, or network access is required. */
#ifdef LEAN_BUNDLED
extern int printf(const char *, ...);
extern int fflush(void *);
#else
#include <stdio.h>
#endif

typedef long long Z;
enum { LIMIT = 32768 };
static const int factorial[6] = {1,1,2,6,24,120};
static int binom[6][6],size[32],label[5],groups[32],n,m;
static int d2[15],ds[15],deg[15],loc[32],p2,ps,M;
static int perm[5],act[120][15],sym,chosen[15],u[5];
static int codes[197],terms;
static int coeff[197],blocks[197],exponent[197][15],mask0[197],mask2[197];
static Z tested,zeros,covered,minimum;
static int bit(int i) {return 1 << i;}
static int single(int i) {
    int j=0;
    while (!(i&bit(j)))++j;
    return j;
}
static void terms_for_permutation(int J,int mask,int done) {
    if(mask!=done){
        int x=single(mask^done),q=mask;
        while(q){
            int y=single(q);
            int avail=1;
            for(int t=0;t<n;t++)if((done&bit(t)) && u[t]==y)avail=0;
            if(avail){
                u[x]=y;
                terms_for_permutation(J,mask,done|bit(x));
            }
            q-=bit(y);
        }
        return;
    }
    int seen=0,cy[5]={0},r=0;
    for(int i=0;i<n;i++)if((mask&bit(i)) && !(seen&bit(i))){
        int t=i;
        do{
            seen|=bit(t);
            cy[t]=bit(r);
            t=u[t];
        }while(t!=i);
        ++r;
    }
    /* The same partition occurs once per cyclic ordering of each block.
       Encode it by its restriction to the selected witnesses. */
    int code=0;
    for(int i=0;i<m;i++)if(J&bit(i))code|=cy[label[i]]<<(5*i);
    int v=0;
    while(v<terms && codes[v]!=code)v++;
    if(v==terms){
        codes[v]=code;
        blocks[v]=r;
        coeff[v]=mask0[v]=mask2[v]=0;
        for(int i=0;i<p2+ps;i++){
            int D=i<p2?d2[i]:ds[i-p2];
            int hit=0;
            for(int j=0;j<m;j++)if(D&J&bit(j))hit|=cy[label[j]];
            if(i<p2){
                if(size[hit]==2)mask0[v]|=bit(i);
                if(size[hit]==0)mask2[v]|=bit(i);
            }else exponent[v][i-p2]=deg[i-p2]-size[hit];
        }
        ++terms;
    }
    coeff[v]+=(((size[J]+r)%2)?1:-1)*factorial[n-2]/factorial[size[mask]-2];
}
static void make_group(int i,int left) {
    if(left){
        for(int j=0;j<m;j++)if(left&bit(j)){
            perm[i]=j;
            make_group(i+1,left^bit(j));
        }
        return;
    }
    for(int a=0;a<m;a++)for(int b=0;b<a;b++)
        if((label[a]==label[b])!=(label[perm[a]]==label[perm[b]]))return;
    for(int a=0;a<ps;a++){
        int d=0;
        for(int j=0;j<m;j++)if(ds[a]&bit(j))d|=bit(perm[j]);
        act[sym][a]=loc[d];
    }
    ++sym;
}
static int canonical(int s) {
    int r=0;
    for(int i=0;i<sym;i++){
        int j=0;
        while(j<s && act[i][j]<s && chosen[act[i][j]]==chosen[j])++j;
        if(j==s)++r;
        else if(act[i][j]<s && chosen[act[i][j]]<chosen[j])return 0;
    }
    return r;
}
/* Precompute the allowed pairs, using a positive integer multiplier
   of 2 per chosen pair which misses every block. */
static int len[197],key[197][LIMIT],mult[197][LIMIT];
static void prepare_pairs(void){
    for(int i=0;i<terms;i++){
        len[i]=0;
        for(int j=0;j<M;j++){
            if(j&mask0[i])continue;
            int f=1;
            for(int b=0;b<p2;b++)if(mask2[i]&j&bit(b))f*=2;
            key[i][len[i]]=j;
            mult[i][len[i]++]=f;
        }
    }
}
static Z weight[16][197],ans[5][LIMIT];
static int leaf(int orbit) {
    ++tested;
    covered+=(Z)orbit*M*n;
    for(int i=0;i<n;i++)for(int z=0;z<M;z++)ans[i][z]=0;
    for(int i=0;i<terms;i++){
        Z a=weight[ps][i];
        if(!a)continue;
        Z *row=ans[n-blocks[i]];
        for(int j=0;j<len[i];j++)row[key[i][j]]+=a*mult[i][j];
    }
    /* Translate P(x) to P(x+1) along the axis of the full set. */
    for(int j=n-1;j>0;j--)for(int k=j-1;k<n-1;k++)
        for(int z=0;z<M;z++)ans[k][z]+=ans[k+1][z];
    for(int k=0;k<n;k++)for(int z=0;z<M;z++){
        Z a=ans[k][z];
        if(a<0){
            printf("FAIL value=%lld full=%d pairs=%d\n",a,k,z);
            for(int j=0;j<ps;j++)printf("h[%d]=%d ",ds[j],chosen[j]);
            printf("\n");
            return 0;
        }
        if(a==0)zeros+=orbit;
        else if(a<minimum)minimum=a;
    }
    return 1;
}
static int recurse(int s){
    int stab=canonical(s);
    if(!stab)return 1;
    if(s==ps)return leaf(sym/stab);
    for(int j=deg[s]-1;j>=0;j--){
        chosen[s]=j;
        for(int i=0;i<terms;i++)weight[s+1][i]=weight[s][i]*binom[exponent[i][s]][j];
        if(!recurse(s+1))return 0;
    }
    return 1;
}
static int solve(const char *labels,int expected){
    n=0;m=0;
    while(labels[m]){
        label[m]=labels[m]-'0';
        if(n<=label[m])n=label[m]+1;
        ++m;
    }
    int top=bit(m)-1;
    Z total=1,product=1;
    p2=ps=terms=sym=0;
    for(int D=top;D;D--){
        groups[D]=0;
        for(int i=0;i<m;i++)if(D&bit(i))groups[D]|=bit(label[i]);
        int d=size[groups[D]];
        total*=d;
        product*=binom[d][d/2];
        if(D==top)continue;
        if(d==2)d2[p2++]=D;
        if(d>=3){loc[D]=ps;ds[ps]=D;deg[ps++]=d;}
    }
    M=bit(p2);
    for(int J=1;J<=top;J++)if(size[groups[J]]>=2)
        terms_for_permutation(J,groups[J],0);
    if(terms!=expected || M>LIMIT || ps>15)return 2;
    make_group(0,top);
    Z sum=0;
    for(int i=0;i<terms;i++){
        weight[0][i]=coeff[i];
        sum+=coeff[i]<0?-coeff[i]:coeff[i];
    }
    if(sum>960 || product>4701849845760LL)return 3;
    prepare_pairs();
    tested=zeros=covered=0;minimum=9000000000000000000LL;
    if(!recurse(0))return 4;
    if(covered!=total)return 5;
    printf("PASS groups=%s terms=%d tested=%lld covered=%lld zero=%lld min_positive=%lld\n",
           labels,terms,tested*M*n,covered,zeros,minimum);
    fflush(0);
    return 0;
}
int main(void){
    for(int i=1;i<32;i++)size[i]=size[i/2]+(i&1);
    for(int i=0;i<=5;i++)for(int j=0;j<=i;j++)
        binom[i][j]=factorial[i]/(factorial[j]*factorial[i-j]);
    const char *cases[7]={"012","0122","0123","01222","01122","01233","01234"};
    int lengths[7]={11,29,47,65,75,119,197};
    for(int i=0;i<7;i++){
        int e=solve(cases[i],lengths[i]);
        if(e)return e;
    }
    return 0;
}

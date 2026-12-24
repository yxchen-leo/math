/* Candidate generator. A separate verifier checks all integers. */
#ifdef LEAN_SYSROOT
extern int printf(const char *, ...);
extern int scanf(const char *, ...);
extern int fflush(void *);
extern int atoi(const char *);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
#define K 15
#define M 421
static int k,n,c,m,limit,variant;
static int a[M+1][K],y[M+1][K],pref[M+1][K],pw[M+1][K];
static int sub(int t);

static int choose(int t, int h, int l,int b) {
    if(l<0||b<0||b>l*h||l>pref[t][h]||b>pw[t][h])return 0;
    if(b+(pref[t][h]-l)*h < pw[t][h])return 0;
    if(--limit <= 0)return -1;
    if(h<2){
        if((h==0&&b!=0) || y[t][0]<l-b || y[t][1]<b)return 0;
        a[t][1]=b; a[t][0]=l-b;
        int descend=1;
        for(int j=k; j>=0; --j){
            y[t-1][j]=y[t][j]-a[t][j];
            if(j<k && y[t-1][j]<y[t-1][j+1])descend=0;
        }
        if(descend)return 1;
        int v=sub(t-1);
        return v>0?v+1:v;
    }
    int high=b/h,lo=b-(h-1)*l;
    if(lo<0)lo=0;
    if(l-pref[t][h-1]>lo)lo=l-pref[t][h-1];
    if(high>y[t][h])high=y[t][h];
    if(h==k||!pref[t][k]||pref[t][h]==pref[t][k]){
        if(y[t][h]&&lo==0)lo=1;
    }
    if(lo>high)return 0;
    int mid=(y[t][h]+(variant==1?0:t/2))/t;
    if(variant==2)mid=high;
    if(variant==3)mid=lo;
    if(mid>high)mid=high;
    if(mid<lo)mid=lo;
    for(int i=0;i<=2*(high-lo);i++){
        int v=mid+(i%2?-(i+1)/2:i/2);
        if(v<lo||v>high)continue;
        a[t][h]=v;
        int z=choose(t,h-1,l-v,b-v*h);
        if(z)return z;
    }
    return 0;
}

static int sub(int t){
    if(!t)return 0;
    int mass=0,weight=0;
    for(int j=0;j<=k;++j){
        mass+=y[t][j];weight+=y[t][j]*j;
        pref[t][j]=mass;
        pw[t][j]=weight;
    }
    if(mass!=t*n||weight!=t*c)return -1;
    return choose(t,k,n,c);
}

int main(int argc,char** argv){
    int cap=argc>=2?atoi(argv[1]):10000;
    while(scanf("%d%d%d%d",&k,&n,&c,&m)==4){
        if(k<2||k>=K||n<2||n>26||m<1||m>=M||c<k||c>n*k)return 1;
        for(int j=0;j<=k;++j)if(scanf("%d",&y[m][j])!=1||y[m][j]<0||y[m][j]>n*m)return 1;
        int done=0;
        for(variant=0;variant<4 && !done;++variant){
            limit=cap;
            int t=sub(m);
            if(t>0){
                done=1;
                printf("%d",t);
                for(int i=m;i>m-t;--i)
                    for(int j=0;j<=k;++j)printf(" %d",a[i][j]);
                printf("\n");
            }
        }
        if(!done)printf("0\n");
    }
    return 0;
}

/* Second enumeration for decreasing multiplicity block partitions.
 * No libraries beyond C11 standard I/O and conversion from decimal.
 * All coordinates refer to layers [0,j]. At most K=14.
 */
#ifdef LEAN_SYSROOT
extern int printf(const char *restrict, ...);
extern int atoi(const char *);
extern void abort(void);
extern int fflush(void *);
#else
#include <stdio.h>
#include <stdlib.h>
#endif

#define S 15
#define N 27
#define M 421

static int massL[S], penalty[S];
static int k, n, c, top, bound, psz, nsz, neutral;
static int vp[S], vn[S], d[S], v[S], period[N];
static unsigned char active[2*N*2*S*S+1][N];
static unsigned long long pruned, generated, base, strips, easy, pending, calls;

static int tri(int j) { return j*(j+1)/2; }
static int min2(int a,int b){return a<b?a:b;}
static int max2(int a,int b){return a>b?a:b;}

/* We can remove a row r and keep monotonicity exactly when
 * r[j] <= d[j]+r[j+1] at every coordinate (r[k+1]=0).
 */
static int peel(int j, int count, int sum, int next) {
    if(j==1) return sum<=count && sum<=d[1]+next && count-sum<=d[0]+sum;
    if(count>massL[j]+(j+1)*next || 2*sum+penalty[j]<j*count)return 0;
    const int high=min2(d[j]+next,sum/j);
    if(j==2){
        const int lower=max2(max2(0,sum-count), (sum-d[1]+2)/3);
        return lower<=high && 3*lower<=d[0]+2*sum-count;
    }
    const int low=max2(0,sum-(j-1)*count);
    for(int r=high;r>=low;--r)
        if(peel(j-1,count-r,sum-j*r,r))return 1;
    return 0;
}

static int removable(void) {
    int x=0, e=0;
    for(int j=0;j<=k;++j){
        penalty[j]=e;
        x+=(j+1)*d[j]; e+=x; massL[j]=x;
        if(j*n>2*c+penalty[j])return 0;
    }
    return peel(k,n,c,0);
}

static void test(int total) {
    int m = total/n;
    if(m<=0 || total!=m*n || m>bound) abort();
    ++generated;
    if(m==1){++base;return;}
    for(int j=0;j<=k;++j)
        if(d[j]>=m && c>=k+j){++strips;return;}
    if(removable()){++easy;return;}
    ++pending;
    /* Only difficult cases are passed to the independent row solver. */
    printf("Q %d %d %d %d",k,n,c,m);
    for(int j=0;j<=k;++j)printf(" %d",d[j]);
    printf("\n");
}

static void walk(int mass, int det, int pi, int ni) {
    ++calls;
    const int addpos = det<0;
    const int stop=addpos?psz:nsz;
    const int *list=addpos?vp:vn;
    for(int i=addpos?pi:ni;i<stop;++i){
        const int j=list[i], w=mass+j+1, e=det+v[j];
        if(w>top)continue;
        if(c>=k+j && d[j]>=bound-1)continue;
        const int r=w%n;
        if(e<-N*2*S*S || e>N*2*S*S)abort();
        unsigned char *on=active[e+N*2*S*S]+r;
        ++d[j];
        if (w>=n && removable()) {++pruned;}
        else if(!e && !r){
            test(w);
        }else if(!*on){
            if(!e && period[r]>0 && w+period[r]*(neutral+1)<=top){
                d[neutral]=period[r];
                test(w+period[r]*(neutral+1));
                d[neutral]=0;
            }
            *on=1;
            walk(w,e,addpos?i:pi,addpos?ni:i);
            *on=0;
        }
        --d[j];
    }
}

static void one(void){
    psz=0; nsz=0; neutral=-1;
    top=n*bound;
    for(int r=0;r<n;++r)period[r]=0;
    for(int j=k;j>=0;--j){
        int z=n*tri(j)-c*(j+1);
        v[j]=z;
        if(z>0)vp[psz++]=j;
        else if(z<0)vn[nsz++]=j;
        else{
            neutral=j;
            for(int t=1;t<=n;++t){
                int r=(n-t*(j+1)%n)%n;
                if(!r){
                    d[j]=t;
                    if(t*(j+1)<=top)test(t*(j+1));
                    d[j]=0;
                    break;
                }
                period[r]=t;
            }
        }
    }
    if(psz && nsz)walk(0,0,0,0);
}

int main(int argc,char** argv){
    if(argc<2)return 1;
    k=atoi(argv[1]);
    if(k<3||k>=S)return 1;
    bound=(k+1)*((k+1)*(k+1)/4)/2;
    /* The adjacent-exchange lemma rules out n>2k-2. */
    int high=2*k-2;
    if(bound>=M||high>=N)return 1;
    int lo=argc>=3?atoi(argv[2]):3;
    int hi=argc>=4?atoi(argv[3]):high;
    if(lo<3||hi>high||lo>hi)return 1;
    for(n=lo;n<=hi;++n){
        for(c=k;2*c<=n*k;++c)one();
        if(generated!=base+strips+easy+pending)abort();
        printf("N %d %d %llu %llu %llu %llu %llu %llu %llu\n",k,n,calls,generated,base,strips,easy,pending,pruned);
        fflush(0);
    }
    return 0;
}

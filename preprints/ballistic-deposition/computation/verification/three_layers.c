/* C99. Finite upper bounds on the expected time per gain in the dual process.
   See ThreeLayers.md for the state and inequalities. No input files needed. */
#ifdef LEAN_BUNDLED
extern int printf(const char *, ...);
extern void *calloc(unsigned long long, unsigned long long);
extern void free(void *);
extern void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#endif

typedef long long Int;
static const Int scale = 100000000000LL;
static int edges[5500];

static void check(int ok) {
    if (!ok) {
        printf("failed internal check\n");
        exit(2);
    }
}

static Int bigger(Int a, Int b) { return a>b ? a : b; }
static Int smaller(Int a, Int b) { return a<b ? a : b; }
static Int up(Int x, Int y) { return x<0 ? x/y : (x+y-1)/y; }

static Int *zeros(int size) {
    check(size>0 && size<5000000);
    Int *p = calloc(size,sizeof(Int));
    check(p != 0);
    return p;
}

static int minimum_size(int n,int k) {
    int a = (int)smaller(n,k);
    return 1+n*a-a*(a-1)/2;
}

/* Internal degree sum with k known interior sites. */
static int interior(int n,int l,int k) {
    int p=0;
    while ((2<<p)<=l) p++;
    int t = 8*((p+2)*l-(2<<p))-3*n*k;
    return (int)smaller(edges[l],t/8);
}

/* Bound sum of count values from a decreasing vector. The total of the
   deficits of the chosen indices from width is at most loss. */
static Int chord(const Int *v,int stride,int width,int count,int loss) {
    check(0<=width && width<=58 && 0<=count && count<5400 && loss>=0);
    if (!width || loss>=count*width) return count*v[0];
    Int left = v[0], right = v[stride*width];
    if (!loss || left==right) return count*right;
    Int gap = left-right, extra=0;
    check(gap>0);
    for (int i=1;i<width;i++) {
        extra=bigger(extra,width*(v[i*stride]-right)-(width-i)*gap);
    }
    return smaller(count*left,count*right+up(gap*loss+count*extra,width));
}

static Int compute(int d,int K,int L,int J,int s,int rounds) {
    int n=2*d;
    check(7<=d && d<=29 && n<K && K<=100 && n+K<L && L<2700);
    check(minimum_size(n,K)<=L && L<=J*s && J*s<5400 && 1<=s && s<=n);
    int w=J+n/s+3, size=(L+n+1)*w;
    Int *row=zeros(size), *next=zeros(size), *bias=zeros((n+K+2)*w);
    Int answer=0;
    for (int step=0;step<rounds;step++) {
        for (int k=K;k>=1;k--) {
            for (int l=L;l>=minimum_size(n,k);l--) {
                int r=(int)smaller(n,k-1);
                Int constant=scale+chord(bias+(n+k-r)*w+l/s,w,r,k,edges[k]);
                Int *v=row+l*w;
                if (k==K) {
                    for (int j=0;j<w;j++) {
                        v[j]=up(constant,k);
                        if (l<L) v[j]=bigger(v[j],v[j+w]);
                    }
                } else {
                    int h=(int)bigger(minimum_size(n,k+1),l);
                    const Int *child=next+h*w;
                    int len=l+n-h;
                    int loss=(int)bigger(0,interior(n,l,k)-n*k);
                    int first=l==L ? J : l/s;
                    Int plain=up(constant+chord(child,w,len,l-k,loss),l);
                    if (l<L) plain=bigger(plain,v[w]);
                    for (int j=0;j<=first;j++) v[j]=plain;
                    for (int j=first+1;j<=J;j++) {
                        int m=j*s,y=m-l;
                        Int cost=constant+chord(child+j,w,len,l-k,loss);
                        int D=(int)bigger(0,interior(n,m,k)-2*n*k+edges[k]);
                        D=(int)smaller(D,(D+edges[y])/2);
                        int rem=(int)smaller(D,(D+y*(s-1-(n%s)))/s);
                        Int extra=chord(v+w+j,1,n/s,y,rem);
                        Int use=up(cost+extra,m);
                        v[j]=bigger(smaller(v[j-1],use),v[j+w]);
                    }
                    for (int j=J+1;j<w;j++) v[j]=v[J];
                }
                for (int j=0;j<w;j++) {
                    check(-scale<v[j] && v[j]<scale);
                    if (j) check(v[j-1]>=v[j]);
                    if (l<L) check(v[j]>=v[j+w]);
                }
                if (l==L) {
                    for (int x=1;x<=n;x++) {
                        for (int j=0;j<w;j++) v[j+x*w]=v[j];
                    }
                }
            }
            Int *t=row;
            row=next;
            next=t;
        }

        answer=0;
        Int base=next[(n+1)*w];
        for (int l=n+1;l<=n+K;l++) {
            for (int j=0;j<=L/s;j++) {
                int i=l*w+j;
                answer=bigger(answer,next[i]-bias[i]);
                bias[i]=next[i]-base;
                check(-scale<bias[i] && bias[i]<=0);
            }
        }
    }
    free(row);
    free(next);
    free(bias);
    check(answer>0);
    return answer;
}

int main(void) {
    for (int x=1;x<5500;x++) {
        edges[x]=edges[x-1];
        for (int bits=x-1;bits;bits>>=1) edges[x]+=2*(bits&1);
    }
    const int dims[]={7,8,9,10,11,12,13,14,15,16,18,20,22,24,26,28,29,0};
    for (int i=0;dims[i];i++) {
        int d=dims[i], n=2*d;
        int K=(d<=8 ? 7 : d<=15 ? 4 : 3)*d;
        int L=(d<=8 ? 10 : d<=15 ? 4 : 3)*d*d;
        int M=(d<=8 ? 24 : d<=15 ? 10 : 6)*d*d;
        int s=d<=8 ? 1 : d<=15 ? n/5 : n/4;
        int J=(M+s-1)/s;
        int rounds=d<=8 ? 6 : d<=15 ? 4 : 3;
        printf("%d %lld\n",d,compute(d,K,L,J,s,rounds));
    }
    return 0;
}

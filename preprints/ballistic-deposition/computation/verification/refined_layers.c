/* Dimensions 6 and 7. See RefinedLayers.md. Standard C99. */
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

#include "grid_bounds.h"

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

static Int least(const Int *v,int stride,int width) {
    Int a=v[0];
    for (int i=1;i<=width;i++) a=smaller(a,v[i*stride]);
    return a;
}

static Int compute(int d) {
    int n=2*d,K=7*d,L=10*d*d,M=24*d*d,rounds=6;
    dimensions(d,K,M);
    check(L>=H[d][K] && n+K<L && L<M && M<=1200);
    int w=M+n+1,size=(L+n+1)*w;
    Int *row=zeros(size), *next=zeros(size), *bias=zeros((n+K+2)*w);
    Int *coef=zeros(size), *old=zeros(size);
    Int answer=0;
    const int *e=E[d][0];
    for (int step=0;step<rounds;step++) {
        for (int k=K;k>=1;k--) {
            for (int l=L;l>=H[d][k];l--) {
                int r=(int)smaller(n,k-1);
                const Int *reset=bias+(n+k-r)*w+l;
                Int C=scale+chord(reset,w,r,k,e[k]);
                Int gain=0;
                if (r>0 && C-scale<k*reset[0])
                    gain=(reset[0]-reset[r*w])/r;
                Int *v=row+l*w,*p=coef+l*w;
                if (k==K) {
                    for (int m=0;m<w;m++) {
                        v[m]=up(C,k);
                        p[m]=gain/k;
                        if (l<L) v[m]=bigger(v[m],v[m+w]);
                    }
                } else {
                    int h=(int)bigger(l,H[d][k+1]), len=l+n-h;
                    int loss=(int)bigger(0,E[d][k][l]-n*k);
                    const Int *child=next+h*w,*c=old+h*w;
                    int A=(l-k)*e[k+1]-2*n*k-(l-k-2)*e[k];
                    int B=l-k-2;
                    if (A<0 || l==L) A=B=0;
                    check(B>=0);
                    Int alpha=least(c,w,len);
                    Int base=up(C+chord(child,w,len,l-k,loss)-alpha*A,l);
                    Int credit=(gain+alpha*B)/l;
                    if (l<L) base=bigger(base,v[w]);
                    int first=l==L ? M : l;
                    for (int m=0;m<=first;m++) {
                        v[m]=base;
                        p[m]=credit;
                    }

                    for (int m=first+1;m<=M;m++) {
                        int y=m-l;
                        int D=(int)bigger(0,E[d][k][m]-2*n*k+e[k]);
                        D=(int)smaller(D,(D+e[y])/2);
                        Int cost=C+chord(child+m,w,len,l-k,loss);
                        cost+=chord(v+w+m,1,n,y,D);
                        alpha=least(c+m,w,len);
                        Int beta=least(p+w+m,1,n);
                        Int f=up(cost-alpha*A,m);
                        Int g=(gain+alpha*B+beta*y)/m;
                        if (v[m-1]<=f) {
                            f=v[m-1];
                            g=p[m-1];
                        }
                        v[m]=bigger(f,v[m+w]);
                        p[m]=g;
                    }
                    for (int m=M+1;m<w;m++) {
                        v[m]=v[M];
                        p[m]=p[M];
                    }
                }
                for (int m=0;m<w;m++) {
                    check(-scale<v[m] && v[m]<scale && 0<=p[m] && p[m]<scale);
                    if (m) check(v[m-1]>=v[m]);
                    if (l<L) check(v[m]>=v[m+w]);
                }
                if (l==L) {
                    for (int t=1;t<=n;t++)
                        for (int m=0;m<w;m++) {
                            v[m+t*w]=v[m];
                            p[m+t*w]=p[m];
                        }
                }
            }
            Int *t=row;
            row=next;
            next=t;
            t=coef;
            coef=old;
            old=t;
        }
        answer=0;
        Int origin=next[(n+1)*w];
        for (int l=n+1;l<=n+K;l++) {
            for (int m=0;m<=L;m++) {
                int i=l*w+m;
                answer=bigger(answer,next[i]-bias[i]);
                bias[i]=next[i]-origin;
                check(-scale<bias[i] && bias[i]<=0);
            }
        }
    }
    free(row);
    free(next);
    free(coef);
    free(old);
    free(bias);
    check(answer>0);
    return answer;
}

int main(void) {
    for (int d=5;d<=7;d++) printf("%d %lld\n",d,compute(d));
    return 0;
}

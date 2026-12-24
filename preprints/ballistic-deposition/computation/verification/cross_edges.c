/* Dimension 5. See CrossEdges.md. Standard C99. */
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

#define verify(cond) do { if (!(cond)) { printf("line %d\n",__LINE__); check(0); } } while (0)

static Int bigger(Int a, Int b) { return a>b ? a : b; }
static Int smaller(Int a, Int b) { return a<b ? a : b; }
static Int up(Int x, Int y) { return x<0 ? x/y : (x+y-1)/y; }

static Int *zeros(int size) {
    verify(size>0 && size<5000000);
    Int *p = calloc(size,sizeof(Int));
    verify(p != 0);
    return p;
}

#include "grid_bounds.h"

/* Bound sum of count values from a decreasing vector. The total of the
   deficits of the chosen indices from width is at most loss. */
static Int chord(const Int *v,int stride,int width,int count,int loss) {
    verify(0<=width && width<=58 && 0<=count && count<5400 && loss>=0);
    if (!width || loss>=count*width) return count*v[0];
    Int left = v[0], right = v[stride*width];
    if (!loss || left==right) return count*right;
    Int gap = left-right, extra=0;
    verify(gap>0);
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


/* A gain per unit below the bound on the sum of index deficits. */
static Int slope(const Int *v,int stride,int width,int count,int loss) {
    if (!width || chord(v,stride,width,count,loss)>=count*v[0]) return 0;
    return (v[0]-v[width*stride])/width;
}

typedef struct {Int value, credit;} Bound;

/* Bound the remaining cost by x minus g times the second deficit. */
static void offer(Bound *r,Int x,Int g,int cap) {
    if (g<0) {
        x-=g*cap;
        g=0;
    }
    if (x<r->value || (x==r->value && g>r->credit)) {
        r->value=x;
        r->credit=g;
    }
}

/* All possible second-group children benefit from increases in m. */
static Int propagation(const Int *v,int stride,int width,int n) {
    Int q=scale;
    for (int i=0;i<=width;i++) {
        const Int *a=v+i*stride;
        for (int j=1;j<=n;j++) q=smaller(q,(a[0]-a[j])/j);
        if (!q) break;
    }
    verify(q>=0 && q<=scale);
    return q;
}

static Bound combine(int d,int k,int l,int m,const Int *v,const Int *W,Int s,Int c) {
    int n=2*d,y=m-l;
    const int *e=E[d][0];
    int a0=E[d][k][l],T=E[d][k][m]-a0,U=e[y],R=n*l-a0,J=n*y;
    int cap=a0-2*n*k+e[k],de=E[d][k][l+1]-a0;
    verify(a0>=0 && a0<=n*l && T>=0 && T<=n*m && R>=0 && cap>=0);
    verify(de>=0 && de<=2*n);
    Int omega=least(W,1,n);
    Int z=(v[0]-v[n])/n;
    int loss=(int)smaller(J,smaller(T+cap,(T+cap+U)/2));
    Bound result={chord(v,1,n,y,loss),s};
    Int slopes[]={z,0,2*omega+c,smaller(s,z)};
    for (int i=0;i<4;i++) {
        Int a=slopes[i];
        Int offset=v[n];
        for (int r=1;r<=n;r++) offset=bigger(offset,v[n-r]-r*a);
        Int credits[]={omega,0,smaller(omega,bigger(0,(a-c)/2))};
        for (int h=0;h<3;h++) {
            Int b=credits[h], f=2*b+c;
            Int r=y*offset-y*de*b-c*R, g=s+y*b+c;
            offer(&result,r+a*U+(a+f)*R,g-(a+f),cap);
            if (a>=f)
                offer(&result,r+up((a+f)*T+(a-f)*U,2),g-up(a+f,2),cap);
            else
                offer(&result,r+a*T+(f-a)*R,g-f,cap);
            Int lambda=bigger(a,up(a+f,2));
            offer(&result,r+lambda*T,g-lambda,cap);
            offer(&result,r+(a+f)*J,g,cap);
            offer(&result,r+a*J+f*R,g-f,cap);
            offer(&result,r+a*T+f*J,g-a,cap);
        }
    }
    return result;
}

static Int compute(int d) {
    int n=2*d,K=7*d,L=9*d*d,M=18*d*d,rounds=8;
    dimensions(d,K,M);
    verify(L>=H[d][K] && n+K<L && L<M && M<=1200);
    int w=M+n+1,size=(L+n+1)*w;
    Int *row=zeros(size), *next=zeros(size), *bias=zeros((n+K+2)*w);
    Int *coef=zeros(size), *old=zeros(size), *second=zeros(size);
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
                Int *v=row+l*w,*p=coef+l*w,*W=second+l*w;
                if (k==K) {
                    for (int m=0;m<w;m++) {
                        v[m]=up(C,k);
                        p[m]=gain/k;
                        W[m]=0;
                        if (l<L) v[m]=bigger(v[m],v[m+w]);
                    }
                } else {
                    int h=(int)bigger(l,H[d][k+1]), len=l+n-h;
                    int loss=(int)bigger(0,E[d][k][l]-n*k);
                    const Int *child=next+h*w,*c=old+h*w;
                    int A=(l-k)*e[k+1]-2*n*k-(l-k-2)*e[k];
                    int B=l-k-2;
                    if (A<0 || l==L) A=B=0;
                    verify(B>=0);
                    Int alpha=least(c,w,len);
                    Int base=up(C+chord(child,w,len,l-k,loss)-alpha*A,l);
                    Int credit=(gain+alpha*B)/l;
                    if (l<L) base=bigger(base,v[w]);
                    int first=l==L ? M : l;
                    for (int m=0;m<=first;m++) {
                        v[m]=base;
                        p[m]=credit;
                        W[m]=(l==L ? 0 : slope(child,w,len,l-k,loss)/l);
                    }

                    for (int m=first+1;m<=M;m++) {
                        int y=m-l;
                        Int cost=C+chord(child+m,w,len,l-k,loss);
                        Int s=slope(child+m,w,len,l-k,loss);
                        Int addition=propagation(child+m,w,len,n);
                        Bound combined=combine(d,k,l,m,v+w+m,W+w+m,s,addition);
                        cost+=combined.value;
                        alpha=least(c+m,w,len);
                        if (addition>0) {
                            for (int j=1;j<=n;j++)
                                alpha=smaller(alpha,least(c+m+j,w,len));
                        }
                        Int beta=least(p+w+m,1,n);
                        Int f=up(cost-alpha*A,m);
                        Int g=(gain+alpha*B+beta*y)/m;
                        Int h2=combined.credit/m;
                        if (v[m-1]<=f) {
                            f=v[m-1];
                            g=p[m-1];
                            h2=W[m-1];
                        }
                        v[m]=bigger(f,v[m+w]);
                        p[m]=g;
                        W[m]=h2;
                    }
                    for (int m=M+1;m<w;m++) {
                        v[m]=v[M];
                        p[m]=p[M];
                        W[m]=W[M];
                    }
                }
                for (int m=0;m<w;m++) {
                    verify(-scale<v[m] && v[m]<scale && 0<=p[m] && p[m]<scale);
                    verify(0<=W[m] && W[m]<scale);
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
                verify(-scale<bias[i] && bias[i]<=0);
            }
        }
    }
    free(row);
    free(next);
    free(coef);
    free(old);
    free(second);
    free(bias);
    verify(answer>0);
    return answer;
}

int main(void) {
    for (int d=4;d<=5;d++) printf("%d %lld\n",d,compute(d));
    return 0;
}

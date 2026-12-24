/* Four layers. See FourLevels.md and CrossEdges.md. */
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
    verify(size>0 && size<16000000);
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
static Int propagation(const Int *v,int stride,int width,int step,int n) {
    Int q=scale;
    for(int i=0;i<=width;i++){
        const Int *u=v+i*stride;
        for(int j=1;j<=n;j++) q=smaller(q,(u[0]-u[j*step])/j);
        if(!q) break;
    }
    verify(0<=q && q<=scale);
    return q;
}

static Bound combine(int d,int k,int l,int m,const Int *v,const Int *W,Int s,Int c,int step) {
    int n=2*d,y=m-l;
    const int *e=E[d][0];
    int a0=E[d][k][l],T=E[d][k][m]-a0,U=e[y],R=n*l-a0,J=n*y;
    int cap=a0-2*n*k+e[k],de=E[d][k][l+1]-a0;
    verify(a0>=0 && a0<=n*l && T>=0 && T<=n*m && R>=0 && cap>=0);
    verify(de>=0 && de<=2*n);
    Int omega=least(W,step,n);
    Int z=(v[0]-v[n*step])/n;
    int loss=(int)smaller(J,smaller(T+cap,(T+cap+U)/2));
    Bound result={chord(v,step,n,y,loss),s};
    Int slopes[]={z,0,2*omega+c,smaller(s,z)};
    for (int i=0;i<4;i++) {
        Int a=slopes[i];
        Int offset=v[n*step];
        for (int r=1;r<=n;r++) offset=bigger(offset,v[(n-r)*step]-r*a);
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


static void copy(Int *v,Int *p,Int *s,int dest,int src){
    v[dest]=v[src];
    p[dest]=p[src];
    s[dest]=s[src];
}

static Int lower(int d,int K,int L,int M,int R,int rounds) {
    int n=2*d;
    dimensions(d,K,R);
    verify(K>n && n+K<L && H[d][K]<=L && L<M && M<R && R<=450);
    for(int k=1;k<=K;k++) {
        verify(H[d][k]>=n+k);
        verify(E[d][0][k]<=k*smaller(n,k-1));
    }
    /* In one k-slice the last three counts have strides w, z and 1. */
    int z=R+n+1, w=(M+n+1)*z, size=(L+n+1)*w;
    int u=M+1, t=(L+1)*u, total=(n+K+2)*t;
    Int *v0=zeros(size), *v1=zeros(size), *p0=zeros(size), *p1=zeros(size);
    Int *s0=zeros(size), *bias=zeros(total), *fresh=zeros(total);
    Int answer=0, states=0;
    const int *e=E[d][0];
    for(int ep=0;ep<rounds;ep++) {
        for(int k=K;k>=1;k--) {
            const int width=(int)smaller(n,k-1), lo=n+k-width;
            for(int l=L;l>=H[d][k];l--) {
                Int *v=v0+l*w, *p=p0+l*w, *s=s0+l*w;
                int h=k==K ? l : (int)bigger(l,H[d][k+1]);
                int len=l+n-h, loss=E[d][k][l]-n*k;
                verify(0<=len && len<=n && loss>=0 && loss<=n*l);
                int extra=0, param=0;
                if(k<K && l<L) {
                    extra=(l-k)*e[k+1]-2*n*k-(l-k-2)*e[k];
                    param=l-k-2;
                    if(extra<0) extra=param=0;
                }
                const Int *q=v1+h*w,*prior=p1+h*w;
                for(int m=M;m>=l;m--) {
                    const int y=m-l;
                    const Int *reset=bias+lo*t+l*u+m;
                    Int C=scale+chord(reset,t,width,k,e[k]);
                    Int gain=slope(reset,t,width,k,e[k]);
                    for(int r=R;r>=m;r--) {
                        int j=m*z+r, rate=k;
                        Int cost=C, first=gain, second=0;
                        if(k<K) {
                            rate=l;
                            cost+=chord(q+j,w,len,l-k,loss);
                            Int child=least(prior+j,w,len);
                            if(l<L) second=slope(q+j,w,len,l-k,loss);
                            if(l<L && y>0) {
                                const Int c=propagation(q+j,w,len,z,n);
                                if(c>0) for(int b=1;b<=n;b++)
                                    child=smaller(child,least(prior+j+b*z,w,len));
                                Bound b=combine(d,k,l,m,v+w+j,s+w+j,second,c,z);
                                cost+=b.value;
                                first+=y*least(p+w+j,z,n);
                                second=b.credit;
                                rate=m;
                            }
                            cost-=child*extra;
                            first+=child*param;

                            /* Fourth group. Ring at a site of D outside C,
                               growing m by one and r by its external degree. */
                            if(l<L && m<M && r>m) {
                                int b=r-m, T=E[d][k][r]-2*n*k+e[k];
                                verify(0<=T && T<=n*r);
                                int D=(int)smaller(n*b,smaller(T,(T+e[b])/2));
                                cost+=chord(v+j+z,1,n,b,D);
                                first+=b*least(p+j+z,1,n);
                                second+=b*least(s+j+z,1,n);
                                rate=r;
                            }
                        }
                        verify(first>=0 && second>=0 && rate>=1);
                        p[j]=first/rate;
                        s[j]=second/rate;
                        Int value=up(cost,rate);
                        if(l<L)value=bigger(value,v[j+w]);
                        if(m<M)value=bigger(value,v[j+z]);
                        if(r<R)value=bigger(value,v[j+1]);
                        verify(-scale<=value && value<=scale && p[j]<=scale && s[j]<=scale);
                        v[j]=value;
                        if(k==1 && l<=n+K && m<=L && r<=M)fresh[l*t+m*u+r]=value;
                        states++;
                    }
                    for(int r=0;r<m;r++) copy(v,p,s,m*z+r,m*z+m);
                    for(int r=R+1;r<z;r++) copy(v,p,s,m*z+r,m*z+R);
                }
                for(int m=0;m<=M+n;m++)if(m<l||m>M) {
                    int from=m<l ? l : M;
                    for(int j=0;j<z;j++)copy(v,p,s,m*z+j,from*z+j);
                }
                if(l==L)for(int b=1;b<=n;b++)
                    for(int j=0;j<w;j++)copy(v,p,s,j+b*w,j);
            }
            Int *swap=v0;v0=v1;v1=swap;
            swap=p0;p0=p1;p1=swap;
        }
        Int anchor=fresh[(n+1)*(t+u+1)];
        answer=0;
        for(int l=n+1;l<=n+K;l++)for(int m=l;m<=L;m++)for(int r=m;r<=M;r++) {
            int j=l*t+m*u+r;
            answer=bigger(answer,fresh[j]-bias[j]);
            bias[j]=fresh[j]-anchor;
            verify(-scale<=bias[j] && bias[j]<=0);
        }
    }
    free(v0);free(v1);free(p0);free(p1);free(s0);free(bias);free(fresh);
    verify(answer>0);
    printf("d=%d level rows=%lld cost=%lld scale=%lld\n",d,states,answer,scale);
    return answer;
}

int main(void) {
    verify(lower(2,16,40,68,114,14)==36752091066LL);
    return 0;
}

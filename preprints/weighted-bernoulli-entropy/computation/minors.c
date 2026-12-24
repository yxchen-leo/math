/* Second traversal of the subset-sum arrangement. C11, m <= 7.
 * Uses minors of the entire matrix to find the rays at each node.
 * No floating point, no probabilistic comparison, no external libraries.
 * Usage: audit 7 [part number, base zero] [number of parts] > part.txt
 * (first line is a JSON summary, at EOF
 * of the computation all representatives are written in discovery order).
 * Integer hash tables use exact keys, collisions are resolved explicitly.
 */
#ifndef MINIMAL_CRT
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#else
/* Optional on Win64 when compiling with Lean's bundled clang. */
extern int printf(const char*,...);
extern int fflush(void*);
extern int atoi(const char*);
extern void exit(int);
extern void *malloc(unsigned long long);
extern void *memset(void*,int,unsigned long long);
extern void *memcpy(void*,const void*,unsigned long long);
extern int memcmp(const void*,const void*,unsigned long long);
#endif

typedef long long I;
typedef unsigned long long U;
#define insist(x) do { if (!(x)) {printf("ERROR line %d: %s\n", __LINE__, #x); fflush(0); exit(1);} } while(0)
enum { N=7, A=128, MAXROWS=1100, TABLE=4096, GLOBAL=1<<20 };
typedef struct { int a[N]; } Row;
typedef struct { I p[A]; } Wedge;
typedef struct { int len; Row v[MAXROWS]; } Rows;
typedef struct { int len; Row v[36]; } Rays;
typedef struct Hist { struct Hist *next; int n; U cells[]; } Hist;
static Hist *indexTable[GLOBAL];
static U (*weights)[N];
static int nWeights=0,capacity=0;
static int m,d,c[N], full;
static int sets[8][36], len[8], first[A], pc[A];
static I visited[8], perBlock[A], total, highDigit;
static U highWeight;
static int mult,part=0,parts=1;

static I gcdI(I a, I b) {
    if (a<0) a=-a;
    if (b<0) b=-b;
    while (b) {I t=a%b; a=b; b=t;}
    return a;
}
static U mix(U x) { return (x^(x>>32))*0x9e3779b97f4a7c15ULL; }

/* Rank r normal multivector. The columns are in gap coordinates.
 * A minor has absolute value at most r! * 7^r, hence even the
 * intermediate sums for r<=6 fit signed 32-bit arithmetic.
 */
static void extend(const Wedge *w, Wedge *t, Row h, int r) {
    for(int l=0;l<len[r+1];++l) {
        int i=sets[r+1][l], sign=1;
        I sum=0;
        for (int b=i;b;b&=b-1) {
            int j=first[b];
            sum+=sign*(I)h.a[j]*w->p[i^(1<<j)];
            sign=-sign;
        }
        t->p[i]=sum;
    }
}
static Row cofactor(const Wedge *w,int b) {
    Row x={{0}};
    int sign=1;
    for(int f=b;f;f&=f-1){
        int i=first[f]; I v=sign*w->p[b^(1<<i)];
        insist(-600000000<=v && v<=600000000);
        x.a[i]=(int)v;
        sign=-sign;
    }
    return x;
}
/* Nullspace extreme rays: fix all but r+1 coordinates at zero.
 * Retain all nonzero cofactor vectors having just one sign.
 * Repeated rays are harmless. */
static int rays(const Wedge *w,int r,Rays *g) {
    int cover=0;
    g->len=0;
    for (int l=0;l<len[r+1];++l) {
        int b=sets[r+1][l];
        Row x=cofactor(w,b);
        int plus=0,minus=0;
        for(int i=0;i<d;++i) {
            if (x.a[i]>0) plus|=1<<i;
            if (x.a[i]<0) minus|=1<<i;
        }
        if ((!plus && !minus) || (plus && minus)) continue;
        if (minus) for (int i=0;i<d;++i) x.a[i]=-x.a[i];
        cover|=plus|minus;
        g->v[g->len++]=x;
    }
    return cover==full;
}
static I dot(Row h,Row x) {
    I y=0;
    for (int i=0;i<d;i++) y+=(I)h.a[i]*x.a[i];
    return y;
}

static void save(U *cells,int count,const U *w) {
    U h=count;
    for(int i=0;i<count;++i) h=mix(h+cells[i]);
    if (parts!=1 && (int)(mix(h)%parts)!=part)return;
    unsigned pos=h>>(64-20);
    for (Hist *t=indexTable[pos]; t; t=t->next)
        if(t->n==count && !memcmp(t->cells,cells,sizeof(U)*count))return;
    Hist *p=(Hist*)malloc(sizeof(Hist)+count*sizeof(U));
    insist(p!=0);
    p->n=count;
    p->next=indexTable[pos];
    memcpy(p->cells,cells,sizeof(U)*count);
    indexTable[pos]=p;
    insist(nWeights<capacity);
    for (int j=0;j<m;++j) weights[nWeights][j]=w[j];
    ++nWeights;
}
/* The key is the sorted multiset of size polynomials of non-singletons.
 * The remaining singletons are forced by the binomial coefficients. */
static void histogram(U *w) {
    U sums[A], table[512], keys[512], cell[A];
    int ids[A], n=1<<m, cnt=0, unique=0;
    memset(table,0,sizeof(table));
    sums[0]=0;
    for (int i=0;i<n;++i) {
        if (i) sums[i]=sums[i&(i-1)]+w[first[i]];
        unsigned p=mix(sums[i])>>55;
        while (table[p] && keys[p]!=sums[i]) p=(p+1)&511;
        if (!table[p]) {keys[p]=sums[i];ids[unique++]=p;}
        table[p]+=1ULL<<(8*pc[i]);
    }
    for (int i=0;i<unique;++i) {
        U v=table[ids[i]];
        if (!(v&(v-1)) && v%255==1) continue;
        int j=cnt++;
        while(j && cell[j-1]>v) {cell[j]=cell[j-1];--j;}
        cell[j]=v;
    }
    save(cell,cnt,w);
}

static void visit(const Wedge *w,int r,const Rows *src,int threshold) {
    int pivot=0;
    for (int k=0;k<len[r];++k) if (w->p[sets[r][k]]){pivot=sets[r][k];break;}
    insist(r==0 || pivot);
    Rays g;
    insist(rays(w,r,&g));
    /* Free coordinates form a dual basis. Negative digits are allowed.
     * The common leading digit is a strictly positive vector in the
     * nullspace, the sum of primitive rays. */
    Row basis[N];
    int num=d-r;
    I big=0;
    for (int h=full^pivot,k=0;h;h&=h-1,++k) {
        int mask=pivot|(h&-h);
        Row b=cofactor(w,mask);
        I gcd=0;
        for (int j=0;j<d;j++) gcd=gcdI(gcd,b.a[j]);
        insist(gcd!=0);
        I v=0;
        for (int j=0;j<d;++j) {
            b.a[j]=(int)(b.a[j]/gcd);
            v+=b.a[j];
            if(v>big)big=v;
            if(-v>big)big=-v;
        }
        basis[k]=b;
    }
    I base=1+2*m*big;
    if(base>highDigit) highDigit=base;
    I gap[N]={0};
    for(int k=0;k<g.len;++k) {
        I cd=0;
        for(int j=0;j<d;j++)cd=gcdI(cd,g.v[k].a[j]);
        for(int j=0;j<d;j++)gap[j]+=g.v[k].a[j]/cd;
    }
    I cur=0, top=0;
    U val[N];
    int at=0;
    const I LIM=0x7fffffffffffffffLL/8;
    for (int j=0;j<d;j++) {
        top+=gap[j];
        I v=top;
        for(int k=0;k<num;k++) {
            I x=0;
            for(int s=0;s<=j;s++) x+=basis[k].a[s];
            insist(0<v && v<(LIM-big)/base);
            v=v*base+x;
        }
        insist(v>cur);
        cur=v;
        for(int t=0;t<c[j];t++) val[at++]=(U)v;
    }
    insist(at==m);
    if((U)cur>highWeight)highWeight=cur;
    histogram(val);
    ++visited[m-d+r]; ++total; ++perBlock[mult];
    if (num==1) return;

    /* A form is restricted using a basis from one nonzero maximal minor.
     * Keep the first representative of each projective restriction.
     * A sign change on the rays is necessary and sufficient. */
    Rows out;
    out.len=0;
    Row key[MAXROWS];
    int slots[TABLE]={0},bound=0;
    for(int j=0;j<src->len;j++) {
        Row h=src->v[j], u={{0}};
        int sign=0;
        for (int i=0;i<g.len && sign!=3;i++) {
            I v=dot(h,g.v[i]);
            sign|=v<0 ? 2 : (v>0);
        }
        if(sign!=3)continue;
        I G=0, values[N];int lead=0;
        for(int k=0;k<num;k++) {
            I v=dot(h,basis[k]);
            if(!lead && v)lead=v>0?1:-1;
            values[k]=v; G=gcdI(G,v);
        }
        insist(lead && G);
        U hash=0;
        for (int k=0;k<num;k++) {
            I v=values[k]/(lead*G);
            insist(-2000000000LL<v && v<2000000000LL);
            u.a[k]=(int)v;
            hash=mix(hash+v);
        }
        unsigned s=hash>>(64-12);
        while (slots[s] && memcmp(key+slots[s]-1,&u,sizeof(u))) s=(s+1)&(TABLE-1);
        if (slots[s])continue;
        int i=out.len++;
        slots[s]=i+1;
        key[i]=u;
        out.v[i]=h;
        if (j<threshold)++bound;
    }
    for(int i=bound;i<out.len;i++){
        Wedge t;
        extend(w,&t,out.v[i],r);
        visit(&t,r+1,&out,i+1);
    }
}
int main(int argc,char**argv) {
    insist(argc==1 || argc==2 || argc==4);
    m=argc>=2 ? atoi(argv[1]) : 6;
    if (argc==4) {
        part=atoi(argv[2]); parts=atoi(argv[3]);
        insist(0<=part && part<parts);
    }
    insist(m>=1 && m<=7);
    capacity=m<7 ? 10000 : (parts==1 ? 3200000 : 900000);
    weights=malloc(capacity*sizeof(*weights));
    insist(weights);
    for(int i=1;i<A;i++) {
        pc[i]=pc[i&(i-1)]+1;
        int j=0;while (!(i&(1<<j))) ++j;
        first[i]=j;
    }
    for(mult=0;mult<(1<<(m-1));mult++) {
        d=1;c[0]=1;
        for(int i=0;i<m-1;i++) {
            if (mult&(1<<i)) c[d++]=1;
            else ++c[d-1];
        }
        full=(1<<d)-1;
        memset(len,0,sizeof(len));
        for(int s=0;s<=full;s++) sets[pc[s]][len[pc[s]]++]=s;
        int n=1;
        for(int j=0;j<d;j++) n*=2*c[j]+1;
        Rows start;start.len=0;
        for(int i=0;i<n/2;i++) {
            int k=i,sum=0;
            Row h={{0}};
            for(int j=d-1;j>=0;j--) {
                sum+=k%(2*c[j]+1)-c[j];
                k/=2*c[j]+1;
                h.a[j]=sum;
            }
            start.v[start.len++]=h;
        }
        Wedge w;
        w.p[0]=1;
        visit(&w,0,&start,0);
    }
    printf("{\"part\":%d,\"parts\":%d,\"m\":%d,\"flats\":%lld,\"histograms\":%d,\"base\":%lld,\"largest\":%llu,\"by_rank\":{",part,parts,m,total,nWeights,highDigit,highWeight);
    for(int i=0;i<m;i++)printf("%s\"%d\":%lld",i?",":"",i,visited[i]);
    printf("},\"blocks\":[");
    for(int i=0;i<(1<<(m-1));i++) printf("%s%lld",i?",":"",perBlock[i]);
    printf("]}\n");
    for(int i=0;i<nWeights;i++)
        for(int j=0;j<m;j++)printf("%llu%s",weights[i][j],j+1==m?"\n":" ");
    fflush(0);
    return 0;
}

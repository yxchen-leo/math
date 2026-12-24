/*
 * Output fibers of positive weighted sums. C11, m<=9.
 * The bit mask splits sorted positive weights into runs of equal values.
 * Every record consists of its length and then the labels in the fiber.
 * Labels are mixed-radix count vectors, with the last coordinate fastest.
 * At m<=8 each entry is an unsigned byte. With m=9 it is a uint16 instead.
 */
#ifdef MINIMAL_CRT
extern int printf(const char*,...);
extern int fflush(void*);
extern int atoi(const char*);
extern void exit(int);
#pragma clang diagnostic ignored "-Wbuiltin-requires-header"
extern void *fopen(const char*,const char*);
extern int fclose(void*);
extern unsigned long long fwrite(const void*,unsigned long long,unsigned long long,void*);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
typedef long long I;
typedef unsigned long long U;
typedef __int128 Wide;
#define check(x) do {if(!(x)){printf("error line %d\n",__LINE__);exit(2);}}while(0)
enum {N=9,L=512,R=130};
typedef struct { I x[N]; int mask; } Ray;
typedef struct { Ray v[R]; int n; } Cone;
typedef struct { int a[L]; int n; } Set;
static int m,d,c[N],n,form[L][N],anchor;
static I large,total,branches,show,count[L+1],ranks[N];
static int maxray=0,maxsize=0;
static void *dest;
#ifdef CHECK_NINE
static void receive(const Set *s);
static void get_table(const char *path,int tag);
static void finish_table(void);
#endif
static U gcdU(U a,U b){while(b){U t=a%b;a=b;b=t;}return a;}
static I eval(const Ray *r,int j){
   I s=0;
   for(int i=0;i<d;i++)s+=r->x[i]*(form[j][i]-form[anchor][i]);
   return s;
}
static void cut(Cone *out,const Cone *k,int j){
    I f[R];
    int plus[R],minus[R],p=0,q=0;
    out->n=0;
    for(int a=0;a<k->n;a++){
        f[a]=eval(&k->v[a],j);
        if(f[a]>0)plus[p++]=a;
        else if(f[a]<0)minus[q++]=a;
        else out->v[out->n++]=k->v[a];
    }
    check(p&&q);
    for(int pp=0;pp<p;++pp)for(int qq=0;qq<q;++qq){
        int a=plus[pp],b=minus[qq];
        int mask=k->v[a].mask|k->v[b].mask;
        int edge=1;
        for(int t=0;t<k->n;t++)
            if(t!=a && t!=b && !(k->v[t].mask&~mask)){edge=0;break;}
        if(!edge)continue;
        check(out->n<R);
        Ray *v=&out->v[out->n++];
        v->mask=mask;U g=0;
        for(int t=0;t<d;++t){
            Wide z=(Wide)f[a]*k->v[b].x[t]-(Wide)f[b]*k->v[a].x[t];
            check(0<=z && z<((Wide)1<<62));
            v->x[t]=(I)z;
            g=gcdU(g,(U)z);
        }
        check(g>0);
        for(int t=0;t<d;++t){
            v->x[t]/=(I)g;
            check(v->x[t]<1000000000000LL);
            if(v->x[t]>large)large=v->x[t];
        }
    }
    check(out->n>0);
    if(out->n>maxray)maxray=out->n;
}
static void emit(const Set *S,int r){
    int low=n,high=0;
    for(int i=0;i<S->n;i++){
        if(S->a[i]<low)low=S->a[i];
        if(S->a[i]>high)high=S->a[i];
    }
    check(low==anchor);
    total++;count[S->n]++;ranks[r]++;
    if(S->n>maxsize)maxsize=S->n;
    if(low+high>n-1)return;
    show++;
    #ifdef CHECK_NINE
    receive(S);
    return;
    #endif
    if(!dest)return;
    if(m<=8){
        unsigned char word[256];check(S->n<256);word[0]=S->n;
        for(int i=0;i<S->n;i++)word[i+1]=S->a[i];
        check(fwrite(word,1,S->n+1,dest)==(U)S->n+1);
    }else{
        unsigned short word[L+1];word[0]=S->n;
        for(int i=0;i<S->n;i++)word[i+1]=S->a[i];
        check(fwrite(word,2,S->n+1,dest)==(U)S->n+1);
    }
}
/* The first row not already forced is the next pivot.
 * An identically zero test is mandatory even for skipped candidates. */
static void walk(const Cone *k,const Set *S,const Set *candidates,int last,int r){
    Set forced,open;branches++;
    forced.n=S->n;open.n=0;
    for(int i=0;i<S->n;i++)forced.a[i]=S->a[i];
    for(int i=0;i<candidates->n;i++){
        int v=candidates->a[i],sgn=0;
        for(int a=0;a<k->n && sgn!=3;a++){
            I val=eval(&k->v[a],v);
            sgn|=val>0?1:(val<0?2:0);
        }
        if(sgn==0){
            if(v<last)return;
            forced.a[forced.n++]=v;
        }else if(sgn==3)open.a[open.n++]=v;
    }
    check(r<d && forced.n>=1);
    emit(&forced,r);
    for(int i=0;i<open.n;i++)if(open.a[i]>last){
        Cone h;
        cut(&h,k,open.a[i]);
        walk(&h,&forced,&open,open.a[i],r+1);
    }
}
int main(int argc,char **argv){
    check(argc==3||argc==4);
    m=atoi(argv[1]);int tag=atoi(argv[2]);
    check(1<=m && m<=N && tag>=0 && tag<(1<<(m-1)));
    #ifdef CHECK_NINE
    check(argc==4 && m==9);
    #else
    if(argc==4){dest=fopen(argv[3],"wb");check(dest);}
    #endif
    d=1;c[0]=1;
    for(int j=0;j<m-1;j++)if(tag&(1<<j))c[d++]=1;else c[d-1]++;
    n=1;
    for(int j=0;j<d;j++)n*=c[j]+1;
    for(int v=0;v<n;v++){
        int x=v,s=0;
        for(int i=d-1;i>=0;i--){
            s+=x%(c[i]+1);x/=(c[i]+1);form[v][i]=s;
        }
    }
    #ifdef CHECK_NINE
    get_table(argv[3],tag);
    #endif
    Cone k={0};k.n=d;maxray=d;
    for(int i=0;i<d;i++){k.v[i].x[i]=1;k.v[i].mask=1<<i;}
    for(anchor=0;anchor<n;anchor++){
        Set empty={0},candidates;
        candidates.n=n;
        for(int i=0;i<n;i++)candidates.a[i]=i;
        walk(&k,&empty,&candidates,anchor,0);
    }
    #ifdef CHECK_NINE
    finish_table();
    #endif
    if(dest)check(fclose(dest)==0);
    printf("{\"m\":%d,\"tag\":%d,\"labels\":%d,\"total\":%lld,\"records\":%lld,\"visits\":%lld,\"largest\":%lld,\"rays\":%d,\"sizes\":[",m,tag,n,total,show,branches,large,maxray);
    for(int i=1;i<=maxsize;i++)printf("%s%lld",i==1?"":",",count[i]);
    printf("],\"rank\":[");
    for(int i=0;i<d;i++)printf("%s%lld",i?",":"",ranks[i]);
    printf("]}\n");fflush(0);
    return 0;
}

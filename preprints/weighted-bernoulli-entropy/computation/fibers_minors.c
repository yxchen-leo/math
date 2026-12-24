/* Second enumeration of single fibers for m <= 8.
 * Choose the largest label as anchor and try the others in reverse order.
 * Construct every ray afresh from the maximal minors of the active equations.
 */
#ifdef MINIMAL_CRT
#pragma clang diagnostic ignored "-Wbuiltin-requires-header"
extern int printf(const char*,...);
extern int fflush(void*);
extern int atoi(const char*);
extern void exit(int);
extern void *fopen(const char*,const char*);
extern int fclose(void*);
extern unsigned long long fwrite(const void*,unsigned long long,unsigned long long,void*);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
typedef long long Z;
#define ensure(x) do {if(!(x)){printf("error %d\n",__LINE__);exit(2);}}while(0)
enum {M=8,V=256};
typedef struct { int n;int list[V]; } Array;
typedef struct { Z a[V]; } Minors;
typedef struct { Z x[M]; } Vec;
static Array masks[M+1];
static int pc[V],bit[V],weight[V][M],h[V][M],labels,dim,m,base;
static Z hits,full,rank[M],size[V+1],visits;
static void *out;
static void extend(const Minors *s,Minors *t,const int *v,int r){
    for(int j=0;j<masks[r].n;j++){
        int I=masks[r].list[j];
        Z a=0;int sign=1;
        for(int b=I;b;b&=b-1){
            int i=bit[b];
            a+=sign*v[i]*s->a[I^(1<<i)];
            sign=-sign;
        }
        t->a[I]=a;
    }
}
/* At most C(8,4) rays, including possible repetitions. */
static int kernel(const Minors *s,int r,Vec rays[70]){
    int n=0;
    for(int j=0;j<masks[r+1].n;j++){
        int I=masks[r+1].list[j];
        Vec v={{0}};
        int side=0,sgn=1;
        for(int b=I;b;b&=b-1){
            int i=bit[b];
            Z t=sgn*s->a[I^(1<<i)];
            v.x[i]=t;
            sgn=-sgn;
            if(!t)continue;
            if(!side)side=t>0?1:-1;
            if((t>0)!=(side>0)){side=0;break;}
        }
        if(side){
            if(side<0)for(int i=0;i<dim;i++)v.x[i]=-v.x[i];
            ensure(n<70);
            rays[n++]=v;
        }
    }
    return n;
}
static int signs(const Vec* g,int n,int j){
    int flag=0;
    for(int v=0;v<n;v++){
        Z t=0;
        for(int i=0;i<dim;i++)t+=h[j][i]*g[v].x[i];
        flag|=(t<0)?1:(t>0?2:0);
        if(flag==3)break;
    }
    return flag;
}
static void search(const Minors *s,int r,int prev,const Array *active,const Array *maybe){
    ++visits;
    Vec g[70];int k=kernel(s,r,g);ensure(k>0);
    Array next,comp;
    next.n=0;comp.n=active->n;
    for(int i=0;i<comp.n;i++)comp.list[i]=active->list[i];
    for(int i=0;i<maybe->n;i++){
        int a=maybe->list[i],flag=signs(g,k,a);
        if(!flag){
            if(a>prev)return;
            comp.list[comp.n++]=a;
        }else if(flag==3)next.list[next.n++]=a;
    }
    int lo=base;
    for(int i=0;i<comp.n;i++)if(comp.list[i]<lo)lo=comp.list[i];
    full++;rank[r]++;size[comp.n]++;
    if(lo+base<=labels-1){
        ensure(comp.n<256);
        unsigned char buf[V];buf[0]=comp.n;
        for(int i=0;i<comp.n;i++)buf[i+1]=comp.list[i];
        if(out)ensure(fwrite(buf,1,comp.n+1,out)==(unsigned)(comp.n+1));
        hits++;
    }
    for(int j=0;j<next.n;j++){
        int a=next.list[j];if(a>=prev)continue;
        ensure(r+1<dim);
        Minors t;
        extend(s,&t,h[a],r+1);
        search(&t,r+1,a,&comp,&next);
    }
}
int main(int argc,char **argv){
    ensure(argc==3||argc==4);
    m=atoi(argv[1]);int code=atoi(argv[2]);
    ensure(m>=1 && m<=M && code>=0 && code<(1<<(m-1)));
    if(argc==4){out=fopen(argv[3],"wb");ensure(out);}
    int c[M]={0};dim=0;int used=0;
    for(int i=1;i<=m;++i)if(i==m || (code&(1<<(i-1)))){
        c[dim++]=i-used;used=i;
    }
    labels=1;
    for(int i=0;i<dim;i++)labels*=1+c[i];
    for(int i=0;i<labels;i++){
        int v=i;
        for(int j=dim-1;j>=0;j--){
            int count=v%(c[j]+1);v/=c[j]+1;
            for(int a=0;a<=j;a++)weight[i][a]+=count;
        }
    }
    for(int i=0;i<(1<<dim);i++){
        if(i){
            pc[i]=1+pc[i&(i-1)];
            while(!(i&(1<<bit[i])))bit[i]++;
        }
        Array *a=masks+pc[i];a->list[a->n++]=i;
    }
    for(base=labels-1;base>=0;base--){
        Array ids={0},init={0};
        init.list[init.n++]=base;
        for(int i=labels-1;i>=0;i--)if(i!=base){
            for(int j=0;j<dim;j++)h[i][j]=weight[i][j]-weight[base][j];
            ids.list[ids.n++]=i;
        }
        Minors zero;zero.a[0]=1;
        search(&zero,0,base,&init,&ids);
    }
    if(out)ensure(fclose(out)==0);
    printf("{\"m\":%d,\"tag\":%d,\"labels\":%d,\"total\":%lld,\"records\":%lld,\"visits\":%lld,\"rank\":[",m,code,labels,full,hits,visits);
    for(int j=0;j<dim;j++)printf("%s%lld",j?",":"",rank[j]);
    int n=V;while(!size[n])--n;
    printf("],\"sizes\":[");
    for(int j=1;j<=n;j++)printf("%s%lld",j>1?",":"",size[j]);
    printf("]}\n");fflush(0);return 0;
}

/* OEIS A351871, all periods. For every mixed start in the small
   triangular region with bound G, follow actual steps to a repeated
   state, to an earlier path, or until gcd > G. Hash collisions only
   EVICT an old entry. Equality always compares the entire pair.
   Any WIDE line must be replayed independently from the indicated
   original start, even if another path later joins that path.
   Clang or GCC supporting __int128 and the overflow builtins. */
extern int printf(const char*,...);
extern int fflush(void*);
extern int atoi(const char*);
extern void *calloc(__SIZE_TYPE__,__SIZE_TYPE__);
extern void exit(int);
typedef unsigned long long U;
typedef __uint128_t W;
static void fail(int i){printf("STOP at line %d\n",i);exit(2);}
#define require(v) do{if(!(v))fail(__LINE__);}while(0)
#define HASH_BITS 23
#define BITS 512
#define LIMBS (BITS/64)
typedef struct { U x,y; } Pair;
static Pair *table;
static U *small;
static int G,box;
static U roots,covered,expired,deferred,steps,deep,large,peak;
static inline int seen(U x,U y) {
    if(x<=(U)box && y<=(U)box){
        U i=(x-1)*(U)box+y-1;
        U mask=1ULL<<(i%64);
        U *u=small+i/64;
        if(*u&mask)return 1;
        *u|=mask;return 0;
    }
    U hash=x*0xd6e8feb86659fd93ULL+y*0x54d4ab6eff2f1599ULL;
    hash=(hash^(hash>>32))*0x9e3779b97f4a7c15ULL;
    Pair *p=table+(hash>>(64-HASH_BITS));
    if(p->x==x && p->y==y)return 1;
    p->x=x;p->y=y;return 0;
}
static inline U direct(U x,U y){
    int bits=__builtin_ctzll(x|y);
    x>>=__builtin_ctzll(x);
    do {
        y>>=__builtin_ctzll(y);
        U d=y<x?x-y:y-x;
        x=y<x?y:x;
        y=d;
    }while(y);
    return x<<bits;
}
typedef struct {U v[LIMBS];int n;} Big;
static inline void trim(Big *x){while(x->n && !x->v[x->n-1])x->n--;}
static inline int trailing(const Big *x){
    for(int i=0;i<x->n;i++) if(x->v[i])return i*64+__builtin_ctzll(x->v[i]);
    fail(__LINE__);return -1;
}
static void shr(Big *x,int k){
    int h=k/64,s=k%64,n=x->n-h;
    for(int i=0;i<n;i++)x->v[i]=(x->v[i+h]>>s) |
        ((s && i+1<n)?(x->v[i+h+1]<<(64-s)):0);
    x->n=n;trim(x);
}
static int cmp(const Big *x,const Big *y){
    if(x->n!=y->n)return x->n-y->n;
    for(int j=x->n-1;j>=0;j--)if(x->v[j]!=y->v[j])return x->v[j]>y->v[j]?1:-1;
    return 0;
}
static void sub(Big *x,const Big *y){
    U borrow=0;
    for(int i=0;i<x->n;i++){
        U m=x->v[i],n=i<y->n?y->v[i]:0;
        x->v[i]=m-n-borrow;
        borrow=m<n || (borrow && m==n);
    }
    require(!borrow);trim(x);
}
#ifndef BASIC
static W pairnum(const Big *x){
    return x->n==2?((W)(x->v[1])<<64)+x->v[0]:(W)x->v[0];
}
static W strip(W x){
    /* x is positive. */
    if((U)x==0)x>>=64;
    return x>>__builtin_ctzll((U)x);
}
static U fast128(const Big *x,const Big *y,int k){
    W a=pairnum(x),b=pairnum(y);
    while((a|b)>>64){
        if(a==b)return (U)G+1;
        W d=a<b?b-a:a-b;
        a=a<b?a:b;
        b=strip(d);
    }
    U g=direct((U)a,(U)b);
    return g>((U)G>>k)?(U)G+1:g<<k;
}
#endif
static U biggcd(Big x,Big y){
    int tx=trailing(&x),ty=trailing(&y);
    int k=tx<ty?tx:ty;
    if(k>=32)return (U)G+1;
    shr(&x,tx);shr(&y,ty);
    while(x.n>1 || y.n>1){
#ifndef BASIC
        if(x.n<=2 && y.n<=2)return fast128(&x,&y,k);
#endif
        int c=cmp(&x,&y);
        if(!c)return (U)G+1;
        Big *a=c>0?&x:&y,*b=c>0?&y:&x;
        sub(a,b);shr(a,trailing(a));
    }
    U d=direct(x.v[0],y.v[0]);
    return d>((U)G>>k)?(U)G+1:d<<k;
}
static int next(Big *a,const Big *b,U g){
    int n=a->n>b->n?a->n:b->n;
    U t=g*g;
    for(int j=0;j<n;j++){
        W v=(W)(j<a->n?a->v[j]:0)+(j<b->n?b->v[j]:0)+t;
        a->v[j]=(U)v;t=(U)(v>>64);
    }
    if(t){
        if(n==LIMBS)return 0;
        a->v[n++]=t;
    }
    a->n=n;
    if(g!=1){
        U r=0;
        for(int j=n-1;j>=0;j--){
            W v=((W)r<<64)+a->v[j];
            a->v[j]=(U)(v/g);r=(U)(v%g);
        }
        require(r==0);trim(a);
    }
    return 1;
}
static void test(int a,int b){
    roots++;
    U x=(U)a,y=(U)b,k=0;
    for(;;){
        if(k>deep)deep=k;
        if(k>=2000000)break;
        if(seen(x,y)){covered++;return;}
        U g=direct(x,y);
        if(g>(U)G){expired++;return;}
        k++;steps++;
        U s;
        if(!__builtin_add_overflow(x,y,&s) && !__builtin_add_overflow(s,g*g,&s)){
            require(s%g==0);
            x=y;y=s/g;continue;
        }
        Big u={{x},1},v={{y},1};
        Big *p=&u,*q=&v;
        for(;;){
            if(!next(p,q,g))goto wide;
            Big *t=p;p=q;q=t;
            if(p->n==1 && q->n==1){x=p->v[0];y=q->v[0];break;}
            if(k>deep)deep=k;
            if(k>=2000000)goto wide;
            U bits=(U)q->n*64-__builtin_clzll(q->v[q->n-1]);
            if(bits>peak)peak=bits;
            g=biggcd(*p,*q);
            if(g>(U)G){expired++;return;}
            k++;large++;steps++;
        }
    }
wide:
    printf("WIDE %d %d %llu\n",a,b,k);deferred++;
}
int main(int ac,char **av){
    if(ac<2)return 1;
    G=atoi(av[1]);
    box=ac>2?atoi(av[2]):(G>14000?42000:3*G);
    require(G>0 && G<=1000000 && box>0 && box<=100000);
    table=calloc(1ULL<<HASH_BITS,sizeof(Pair));
    small=calloc(((U)box*box+63)/64,sizeof(U));require(table && small);
    for(int a=1;a<=G;a++){
        for(int b=1;b<=G && b<=a+1;b++)
            if(!(a&b&1))test(a,b);
        if(a%1000==0){printf("THROUGH %d roots=%llu steps=%llu deep=%llu wide=%llu\n",
            a,roots,steps,deep,deferred);fflush(0);}
    }
    require(roots==expired+covered+deferred);
    printf("END G=%d box=%d roots=%llu hits=%llu exits=%llu steps=%llu deep=%llu large=%llu peakWide=%llu wide=%llu\n",
       G,box,roots,covered,expired,steps,deep,large,peak,deferred);
    return 0;
}

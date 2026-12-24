/* Large prime complement to pyramid.c.
   hi_t < lo_p^2 implies one and only one prime p in [lo_p,hi_p] for every
   admitted t. Enumerate t=mp by p; collect odd roots mod m once. For each
   p with roots, invert all eligible m at once using the product rule.
   The traversal is independent of the main search's final CRT stage. */
#define main pyramid_small_main
#include "pyramid.c"
#undef main
extern void qsort(void*,U,U,int(*)(const void*,const void*));
typedef struct {W m,r;} Pair;
typedef struct {W m,start,prod;} Group;
static Pair *pair;
static Group *grp;
static W npair,nm,nlimit;
static W bound;
static int compare(const void *a,const void *b){
  Pair x=*(const Pair*)a,y=*(const Pair*)b;
  return x.m!=y.m?(int)x.m-(int)y.m:(int)x.r-(int)y.r;
}
static void visit(U t,U r,W idx){
  REQUIRE(npair<nlimit&&t<=bound&&r<t&&(r&1));
  pair[npair++]=(Pair){(W)t,(W)r};
  U cap=bound/t;
  for(W h=idx;h<plen&&plist[h].p<=cap;++h){
    Prime *x=&plist[h];
    U m=x->p; W len=x->nr; U *z=x->first;
    for(int ix=x->next;;){
      U inv=invmod(t%m,m);
      U rem=r%m;
      for(W a=0;a<len;a++)
        visit(t*m,r+t*(modsub(z[a],rem,m)*inv%m),h+1);
      if(!ix||powers[ix].m>cap)break;
      Power *u=&powers[ix];m=u->m;len=u->nr;z=u->z;ix=u->next;
    }
  }
}
static void collect(void){
  U top=hi_t; hi_t=bound;
  nlimit=12*bound+90;pair=calloc(nlimit,sizeof(*pair));REQUIRE(pair);
  primes(bound);
  Prime *a=&plist[0]; REQUIRE(a->p==2);
  visit(2,1,1);
  for(int h=a->next;h;h=powers[h].next)
    for(W i=0;i<powers[h].nr;++i)visit(powers[h].m,powers[h].z[i],1);
  hi_t=top;
  qsort(pair,npair,sizeof(*pair),compare);
  grp=calloc((bound>>1)+1,sizeof(*grp));REQUIRE(grp);
  for(W i=0;i<npair;i++){
    W m=pair[i].m;
    if(!i||m!=pair[i-1].m)grp[nm++]=(Group){m,i,0};
    else REQUIRE(pair[i].r>pair[i-1].r);
    REQUIRE((F(pair[i].r)-K)%m==0);
  }
  grp[nm]=(Group){bound+1,npair,0};
  printf("init max_cofactor=%u nmoduli=%u nroots=%u\n",bound,nm,npair);fflush(0);
}
/* For x < 2^64, the true quotient and this rounded-down quotient differ
   by at most one. This reduces all multiplies involving a fixed odd prime. */
static inline U red(U x,U p,U reciprocal){
  U v=x-((U)(((Big)x*reciprocal)>>64))*p;
  return v>=p?v-p:v;
}
static W i0,i1;
static void process(U p){
  while(i1&&p*grp[i1-1].m>hi_t)--i1;
  while(i0&&p*grp[i0-1].m>=lo_t)--i0;
  if(i0>=i1)return;
  U z[3],s=roots((W)p,z);
  if(!s)return;
  U rec=~(U)0/p;
  U prod=1;
  for(W i=i0;i<i1;i++){
    grp[i].prod=(W)prod;
    prod=red(prod*grp[i].m,p,rec);
  }
  prod=invmod(prod,p);
  for(W end=i1;end>i0;){
    W i=--end;
    U m=grp[i].m,t=m*p;
    U inv=red(prod*grp[i].prod,p,rec);
    prod=red(prod*m,p,rec);
    for(W k=grp[i].start;k<grp[i+1].start;++k){
      U r=pair[k].r;
      for(W b=0;b<s;++b){
        U v=red((z[b]+p-r)*inv,p,rec);
        U x=m*v+r;
        ++nt;
        scan_root(t,x,0);scan_root(t,t-x,1);
      }
    }
  }
  REQUIRE(prod==1);
}
static void run_large(void){
  REQUIRE(hi_t<lo_p*lo_p&&hi_t/lo_p<=1100000);
  if(hi_t/lo_p<2)return;
  bound=(W)(hi_t/lo_p);
  collect();i0=i1=nm;
  enum {L=262144,TOP=47000};
  Byte *sieve=calloc(L,sizeof(*sieve));
  REQUIRE(sieve);
  Byte base[TOP]={0};
  W list[5100],n=0;
  for(U q=2;q*q<=hi_p;++q){
    if(base[q])continue;
    list[n++]=(W)q;
    for(U h=q*q;h<TOP;h+=q)base[h]=1;
  }
  for(U start=lo_p;start<=hi_p;start+=L){
    U end=start+L-1;if(end>hi_p)end=hi_p;
    for(W i=0;i<L;++i)sieve[i]=0;
    for(W j=0;j<n;++j){
      U p=list[j],u=(start+p-1)/p*p;
      if(u<p*p)u=p*p;
      for(;u<=end;u+=p)sieve[u-start]=1;
    }
    for(U x=start;x<=end;++x)if(!sieve[x-start])process(x);
  }
  free(sieve);
}
int main(int argc,char**argv){
  if(argc==3){K=24*number(argv[1]);selftest(number(argv[2]));return 0;}
  if(argc!=11){printf("n tmin tmax jmin jmax pmin pmax Amin Amax allhits\n");return 1;}
  K=24*number(argv[1]);lo_t=number(argv[2]);hi_t=number(argv[3]);
  jlo=number(argv[4]);jhi=number(argv[5]);lo_p=number(argv[6]);hi_p=number(argv[7]);
  lo_A=number(argv[8]);hi_A=number(argv[9]);allhits=number(argv[10]);
  REQUIRE(0<K&&K<1000000000&&lo_t>=2&&hi_t>=lo_t&&hi_t<((U)1<<40)&&jlo<=jhi&&jhi<((U)1<<30));
  REQUIRE(lo_A>=1&&hi_A>=lo_A&&hi_A<((U)1<<53)&&lo_p>=2&&hi_p>=lo_p&&hi_p<=2000000000);
  REQUIRE((Big)(hi_A+hi_t)*(hi_A+hi_t)*(jhi+1)<((Big)1<<125));
  prepare();run_large();
  printf("done n=%llu t=%llu..%llu p=%llu..%llu j=%llu..%llu A=%llu..%llu roots=%llu classes=%llu blocks=%llu survive=%llu squares=%llu hits=%llu\n",
    K/24,lo_t,hi_t,lo_p,hi_p,jlo,jhi,lo_A,hi_A,nt,nclasses,nblocks,nsurvive,nsquare,nfound);fflush(0);
  return 0;
}

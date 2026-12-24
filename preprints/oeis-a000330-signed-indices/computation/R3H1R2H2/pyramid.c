/* Search P(a)+P(b)+P(c)=n, P(k)=k(k+1)(2k+1)/6, signed indices.
   x=2k+1, 24P(k)=F(x)=x^3-x. Let A,B,C be positive odd numbers.
   F(A)+F(B)-F(C)=s*24*n, s=+1 or -1, t=C-B=2d>0.
   For each root A=r+j*t of F(A)=s*24*n (mod t), require
     (F(A)-s*24*n)/t + 1-d^2 = 3 u^2,  u=B+d.
   Search only B>=A. Verifies each output over the integers.
   This is a bounded witness search, not a test for global impossibility. */
typedef unsigned long long U;
typedef long long I;
typedef unsigned int W;
typedef unsigned char Byte;
typedef unsigned __int128 Big;
typedef __int128 Z;
extern int printf(const char*,...);
extern int fflush(void*);
extern I strtoll(const char*,char**,int);
extern void *calloc(U,U);
extern void free(void*);
extern void exit(int);
static void die(const char *m){printf("ERROR %s\n",m);fflush(0);exit(2);}
#define REQUIRE(x) do{if(!(x))die(#x);}while(0)
static U number(const char *s){char* e=0;I v=strtoll(s,&e,10);REQUIRE(v>=0&&e!=s&&!*e);return (U)v;}
static U K,lo_t,hi_t,jlo,jhi,lo_p,hi_p,lo_A,hi_A;
static U nclasses,nblocks,nsurvive,nsquare,nprimes,nfound;
static int allhits;
static U modsub(U x,U y,U m){return x>=y?x-y:m-(y-x);}
static U invmod(U a,U b){
  I x=1,y=0; U m=b;
  if(b==1)return 0;
  while(b){U q=a/b,c=a-b*q; I z=x-(I)q*y;
    a=b;b=c;x=y;y=z;}
  REQUIRE(a==1);
  return x<0?x+(I)m:x;
}
static Z F(I a){return (Z)a*a*a-a;}
static W mexp(U a,U b,W p){
  U x=1;
  while(b){if(b&1)x=(x*a)%p; a=(a*a)%p;b>>=1;}
  return x;
}
/* Power in F_p[X]/(X^3-X-K); only odd primes p<2^31 occur here. */
typedef struct{U a,b,c;} poly;
static inline poly pprod(poly f,poly g,W p,U k){
  U c0=f.a*g.a,c1=f.a*g.b+f.b*g.a,c2=f.a*g.c+f.b*g.b+f.c*g.a;
  U c3=f.b*g.c+f.c*g.b,c4=f.c*g.c;
  return (poly){(c0+k*(c3%p))%p,(c1+c3+k*(c4%p))%p,(c2+c4)%p};
}
static poly pexp(W j,W b,W p,U k){
  poly f={j%p,1,0},g={1,0,0};
  while(b){if(b&1)g=pprod(g,f,p,k);b>>=1;if(b)f=pprod(f,f,p,k);}
  return g;
}
/* Obtain one root from gcd(f,g). If the gcd has degree two, take
   the complementary root using the trace. Return p when g is zero or coprime. */
static W one_root(poly g,W p,U k){
  if(!g.c){
    if(!g.b)return p;
    U x=(p-g.a)*invmod(g.b,p)%p;
    return ((x*x%p)*x+p-x)%p==k?x:p;
  }
  U h=invmod(g.c,p);
  U v=g.a*h%p,w=g.b*h%p; /* X^2+wX+v */
  U a=(w*v+p-k)%p, b=(w*w+2*(U)p-v-1)%p;
  if(!b)return !a?w:p;
  U x=(p-a)*invmod(b,p)%p;
  return (x*x+w*x+v)%p==0 && ((x*x%p)*x+p-x)%p==k?x:p;
}
static W msqrt(W a,W p){
  if(!a)return 0;
  if(p%4==3)return mexp(a,(p+1)/4,p);
  W q=p-1,w=0;
  while(!(q&1))q>>=1,++w;
  W h=2;while(h<p&&mexp(h,p/2,p)!=p-1)h++;
  REQUIRE(h<p);
  U c=mexp(h,q,p),r=mexp(a,(q+1)/2,p),t=mexp(a,q,p);
  while(t!=1){
    W j=0;U y=t;
    while(y!=1&&j<w)y=y*y%p,++j;
    REQUIRE(j<w);
    U b=mexp(c,1u<<(w-j-1),p);c=b*b%p;
    r=r*b%p;t=t*c%p;w=j;
  }
  return r;
}
/* Distinct roots of F(x)=K mod p. At p=2 we only use odd roots. */
static W roots(W p,U *z){
  U k=K%p;
  if(p<150){
    W count=0;
    for(U x=(p==2);x<p;++x)if((x*x*x+p-x)%p==k)z[count++]=x;
    return count;
  }
  poly a=pexp(0,p,p,k);a.b=modsub(a.b,1,p);W r;
  if(!a.a&&!a.b&&!a.c){
    r=p;
    for(W j=0;j<p&&r==p;++j){
      poly h=pexp(j,p/2,p,k);
      h.a=modsub(h.a,1,p);r=one_root(h,p,k);
    }
    REQUIRE(r!=p);
  }else{
    r=one_root(a,p,k);
    if(r==p)return 0;
  }
  z[0]=r;
  U disc=(4+p-(3*(U)r*r)%p)%p;
  if(disc&&mexp(disc,p/2,p)==p-1)return 1;
  U w=msqrt(disc,p);
  U b=modsub(w,r,p);b=(b+(b&1)*p)/2;
  U c=(2*(U)p-b-r)%p;
  W cnt=1;
  if(b!=r)z[cnt++]=b;
  if(c!=r&&c!=b)z[cnt++]=c;
  return cnt;
}
/* Collapsing 64 consecutive j-values into one word gives a factored CRT filter. */
static U mask2[128][32][64];
static Byte inv64[64];
static const W small[]={5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61};
enum{NP=sizeof(small)/sizeof(small[0])};
static U mask[2][NP][61][61];
static void prepare(void){
  for(W a=1;a<64;a+=2)inv64[a]=invmod(a,64);
  for(W t=0;t<128;t+=2)for(W r=1;r<64;r+=2){
    W d=t>>1; U good=0;
    for(W u=1-(d&1);u<64;u+=2)good|=1ULL<<((3*u*u)&63);
    for(W c=0;c<64;c++){
      U bits=0;
      for(W j=0;j<64;++j){
        W a=c+1-d*d+j*(3*r*r-1+j*(3*r*t+j*t*t));
        if((good>>(a&63))&1)bits|=1ULL<<j;
      }
      mask2[t][r>>1][c]=bits;
    }
  }
  for(W k=0;k<NP;++k){
    W p=small[k];U sq=0;
    for(W a=0;a<p;++a)sq|=1ULL<<(a*a%p);
    for(W t=0;t<p;++t)for(W r=0;r<p;++r)for(W s=0;s<2;++s){
      U bits=0,d=t*(p+1)/2%p,m=(1+p-d*d%p)%p,kk=s?(p-K%p)%p:K%p;
      for(W j=0;j<64;++j){
        U a=(r+j*t)%p,b=(a*a*a+2*p-a-kk)%p;
        if((sq>>((3*t*(b+m*t))%p))&1)bits|=1ULL<<j;
      }
      mask[s][k][t][r]=bits;
    }
  }
}
static inline U lowdiv(U t,U r,I k){
  W shift=__builtin_ctzll(t);
  return (((r*r*r-r-(U)k)>>shift)*inv64[(t>>shift)&63])&63;
}
static inline U square_root(Big n){
  double g=__builtin_sqrt((double)n);
  U v=(U)g;
  while((Big)v*v>n)--v;
  while((Big)(v+1)*(v+1)<=n)++v;
  return v;
}
static void report(U A,U B,U C,W s){
  I sign=s?-1:1;
  I a=(sign*(I)A-1)/2,b=(sign*(I)B-1)/2,c=(-sign*(I)C-1)/2;
  printf("FOUND n=%llu a=%lld b=%lld c=%lld A=%llu B=%llu C=%llu t=%llu sign=%lld\n",K/24,a,b,c,A,B,C,C-B,sign);fflush(0);
  nfound++; if(!allhits)exit(0);
}
static inline void scan_root(U t,U r,W s){
  I k=s?-(I)K:(I)K;
  U left=jlo,right=jhi;
  if(lo_A>r){U b=(lo_A-r+t-1)/t; if(left<b)left=b;}
  if(hi_A<r)return;
  U b=(hi_A-r)/t;
  if(right>b)right=b;
  if(left>right)return;
  nclasses++;
  U d=t>>1;
  U baseMask=mask2[t&127][(r&63)>>1][lowdiv(t,r,k)];
  if(!baseMask)return;
  U block=left&~(U)63,last=right&~(U)63;
  for(;;block+=64){
    nblocks++;
    U bits=baseMask;
    if(block<=left)bits&=~0ULL<<(left&63);
    if(block==last)bits&=~0ULL>>(63-(right&63));
    U a0=r+t*block;
    #define SCREEN(ix,p) if(bits) bits&=mask[s][ix][t%p][a0%p]
    SCREEN(0,5); SCREEN(1,7); SCREEN(2,11); SCREEN(3,13);
    SCREEN(4,17);SCREEN(5,19);SCREEN(6,23);SCREEN(7,29);
    SCREEN(8,31);SCREEN(9,37);SCREEN(10,41);SCREEN(11,43);
    SCREEN(12,47);SCREEN(13,53);SCREEN(14,59);SCREEN(15,61);
    #undef SCREEN
    if(bits){
      Z g=F((I)r)-k;
      REQUIRE(g%(Z)t==0);
      Z c=g/(Z)t+1-(Z)d*d;
      do{
        U j=block+__builtin_ctzll(bits);bits&=bits-1;
        U A=r+t*j;
        Z v=c+j*(3*(Z)r*r-1+((Z)A+2*r)*t*j);
        nsurvive++;
        if(v<=0||v%3)continue;
        Big u2=(Big)v/3;
        if(u2<(Big)(A+d)*(A+d))continue;
        ++nsquare;
        U u=square_root(u2);
        if((Big)u*u==u2&&((u+d)&1))report(A,u-d,u+d,s);
      }while(bits);
    }
    if(block==last)break;
  }
}
#define MAX_LIFTS 32768
typedef struct{W p; W nr; U first[3]; int next;} Prime;
typedef struct{U m;W nr;int next; U *z;} Power;
static Prime *plist;
static W plen;
static Power powers[200000];
static int pwlen;
static void add_prime(W p){
  U a[3]; W nr=roots(p,a);++nprimes;
  if(!nr)return;
  Prime *e=&plist[plen++];
  e->p=p;e->nr=nr;e->next=0;
  U v=p;U *cur=e->first;
  for(W i=0;i<nr;i++){cur[i]=a[i];REQUIRE((F((I)a[i])-K)%p==0);}
  int *link=&e->next;
  U temp[MAX_LIFTS];
  while(v<=hi_t/p&&nr){
    W n=0;
    for(W i=0;i<nr;++i){
      U r=cur[i];
      Z g=(F((I)r)-K)/(Z)v;
      U c=(g%p+p)%p, rp=r%p;
      U der=(3*rp*rp+p-1)%p;
      if(!der){
        if(!c){
          REQUIRE(n+p<=MAX_LIFTS);
          for(W j=0;j<p;++j)temp[n++]=r+v*j;
        }
      }else{
        REQUIRE(n<MAX_LIFTS);U j=(p-c)*invmod(der,p)%p;
        temp[n++]=r+v*j;
      }
    }
    if(!n)break;
    v*=p;++pwlen;REQUIRE(pwlen<200000);
    Power *u=&powers[pwlen];*link=pwlen;link=&u->next;
    u->m=v;u->nr=n;u->next=0;
    u->z=cur=calloc(n,sizeof(U));REQUIRE(cur);
    nr=n;
    for(W i=0;i<nr;i++){cur[i]=temp[i]; REQUIRE((F((I)cur[i])-K)%(Z)v==0);}
  }
}
static void primes(W B){
  Byte *sieve=calloc((B>>1)+1,1); REQUIRE(sieve);
  W count=1;
  for(U p=3;p<=B;p+=2)if(!sieve[p>>1]){
    ++count;
    if(p*p<=B)for(U i=p*p;i<=B;i+=p+p)sieve[i>>1]=1;
  }
  plist=calloc(count+1,sizeof(Prime));REQUIRE(plist);
  add_prime(2);
  for(W p=3;p<=B;p+=2)if(!sieve[p>>1])add_prime(p);
  free(sieve);
}
static U nt;
static W lower_prime(W first,U q){
  W hi=plen;
  while(first<hi){
    W j=first+(hi-first)/2;
    if(plist[j].p<q)first=j+1;else hi=j;
  }
  return first;
}
static void extend(U t,U r,W idx,W largest){
  if(t>=lo_t&&largest>=lo_p){
    nt++;
    scan_root(t,r,0);scan_root(t,t-r,1);
  }
  U cap=hi_t/t;
  if(idx>=plen||plist[idx].p>cap)return;
  U need=(lo_t-1)/t+1;
  W h=idx;
  while(h<plen){
    Prime *x=&plist[h];
    U p=x->p;if(p>cap)break;
    /* If p^2 exceeds cap, only a last factor p may occur. */
    if(p*p>cap&&(p<need||p<lo_p)){
      h=lower_prime(h,(need>lo_p?need:lo_p));
      continue;
    }
    U m=p; W len=x->nr; U *z=x->first;
    int i=x->next;
    for(;;){
      U prod=t*m;
      if((prod>=lo_t&&p>=lo_p)||prod<=hi_t/p){
        U inv=invmod(t%m,m);
        U rem=r%m;
        if(m<(1ULL<<32)){
          for(W a=0;a<len;a++){
            U s=modsub(z[a],rem,m)*inv%m;
            extend(prod,r+t*s,h+1,(W)p);
          }
        }else{
          for(W a=0;a<len;a++){
            U s=(Big)modsub(z[a],rem,m)*inv%m;
            extend(prod,r+t*s,h+1,(W)p);
          }
        }
      }
      if(i==0||powers[i].m>cap)break;
      Power *u=&powers[i];m=u->m;len=u->nr;z=u->z;i=u->next;
    }
    h++;
  }
}
static void run(void){
  primes((W)hi_p);
  printf("init primes=%llu valid=%u powers=%d\n",nprimes,plen,pwlen);fflush(0);
  Prime *a=&plist[0];REQUIRE(a->p==2&&a->nr==1&&a->first[0]==1);
  extend(2,1,1,2);
  for(int h=a->next;h;h=powers[h].next){
    for(W i=0;i<powers[h].nr;++i)extend(powers[h].m,powers[h].z[i],1,2);
  }
}
static void selftest(W top){
  Byte *sieve=calloc((top>>1)+1,1); REQUIRE(sieve);
  U z[3];U n=0;
  for(U p=2;p<=top;p+=(p==2?1:2)){
    if(sieve[p>>1])continue;
    if(p!=2)for(U i=p*p;i<=top;i+=p+p)sieve[i>>1]=1;
    U m=roots(p,z);
    U c=0;
    for(U j=p==2;j<p;j++){
      if((F(j)-K)%(Z)p==0){
        ++c;
        W seen=0;
        for(W i=0;i<m;++i)seen+=(j==z[i]);
        REQUIRE(seen==1);
      }
    }
    REQUIRE(m==c);n++;
  }
  printf("prime comparisons ok %llu\n",n);free(sieve);
}
int main(int argc,char**argv){
  if(argc==3){K=24*number(argv[1]);selftest(number(argv[2]));return 0;}
  if(argc!=11){printf("n tmin tmax jmin jmax pmin pmax Amin Amax allhits\n");return 1;}
  K=24*number(argv[1]);lo_t=number(argv[2]);hi_t=number(argv[3]);
  jlo=number(argv[4]);jhi=number(argv[5]);lo_p=number(argv[6]);hi_p=number(argv[7]);
  lo_A=number(argv[8]);hi_A=number(argv[9]);allhits=number(argv[10]);
  REQUIRE(0<K&&K<1000000000&&lo_t>=2&&hi_t>=lo_t&&hi_t<((U)1<<40)&&jlo<=jhi&&jhi<((U)1<<30));
  REQUIRE(lo_A>=1&&hi_A>=lo_A&&hi_A<((U)1<<53)&&lo_p>=2&&hi_p>=lo_p&&hi_p<=64000000);
  REQUIRE((Big)(hi_A+hi_t)*(hi_A+hi_t)*(jhi+1)<((Big)1<<125));
  prepare();run();
  printf("done n=%llu t=%llu..%llu p=%llu..%llu j=%llu..%llu A=%llu..%llu roots=%llu classes=%llu blocks=%llu survive=%llu squares=%llu hits=%llu\n",
    K/24,lo_t,hi_t,lo_p,hi_p,jlo,jhi,lo_A,hi_A,nt,nclasses,nblocks,nsurvive,nsquare,nfound);fflush(0);
  return 0;
}

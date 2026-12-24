/* Rigorous fixed point interval sums on odd q in (z^5/2,z^5].
 * Build with clang or gcc at -O3 on a 64-bit platform with __int128.
 * ParityFinite.py supplies and verifies the exact H cutoff.
 * These declarations also allow a minimal bundled clang without C headers.
 */
extern int printf(const char *, ...);
typedef unsigned long long U;
typedef long long I;
typedef __int128 Wide;
typedef struct { I lo, hi; } Interval;
typedef struct { Wide lo, hi; } Total;
typedef struct {
    U rem;
    unsigned p[12];
    unsigned char exponent[12], count;
} Entry;
typedef struct { Interval C, prime, odd; int triple; } Terms;
#define BLOCK (1U<<16)
#define Q (1ULL<<29)
#define MAXPRIME 100000
#define LOGERR 100
#define LOG2LOW 372130558LL
static unsigned char composite[MAXPRIME+1];
static Entry entry[BLOCK];
static I logs[MAXPRIME+1];
static int primes[11000], pc;

/* Return a lower bound for Q*log(x). The upper bound is this plus 100
 * for 1 <= x <= 10^10. The Python companion proves the constants.
 */
static I loglo(U x) {
    unsigned k=63u-(unsigned)__builtin_clzll(x);
    U b=1ULL<<k;
    U y=((x-b)*Q)/(x+b);
    U y2=(y*y)>>29;
    U t=y, s=y;
    for(unsigned j=1;j<=10 && t;j++) {
        t=(t*y2)>>29;
        s+=t/(2*j+1);
    }
    return (I)(2*s)+k*LOG2LOW;
}

static void initialize(void) {
    for(unsigned p=2;p<=MAXPRIME;p++) {
        if(composite[p]) continue;
        logs[p]=loglo(p);
        if(p>=3) primes[pc++]=(int)p;
        if(p<=MAXPRIME/p)
            for(unsigned j=p*p;j<=MAXPRIME;j+=p) composite[j]=1;
    }
}

static void segment(U low, unsigned len) {
    U high=low+2*(U)(len-1);
    for(unsigned i=0;i<len;i++) {
        entry[i].rem=low+2*(U)i;
        entry[i].count=0;
    }
    for(int j=0;j<pc;j++) {
        U p=primes[j];
        if(p*p>high) break;
        U first=(low+p-1)/p*p;
        if(!(first&1)) first+=p;
        for(U i=(first-low)/2;i<len;i+=p) {
            Entry *e=entry+i;
            unsigned t=e->count++;
            e->p[t]=(unsigned)p;
            unsigned k=0;
            do {e->rem/=p; k++;} while(e->rem%p==0);
            e->exponent[t]=(unsigned char)k;
        }
    }
}

static void addlog(Interval *v, int c, I lower) {
    I r=lower*c;
    v->lo+=r;
    v->hi+=r;
    if(c>0) v->hi+=(I)c*LOGERR;
    if(c<0) v->lo+=(I)c*LOGERR;
}

static void addprod(Total *s, Interval a, Interval b) {
    if((a.lo==0 && a.hi==0) || (b.lo==0 && b.hi==0)) return;
    Wide x=(Wide)a.lo*b.lo, y=(Wide)a.lo*b.hi;
    Wide z=(Wide)a.hi*b.lo, w=(Wide)a.hi*b.hi;
    Wide lo=x<y?x:y, hi=x>y?x:y;
    if(lo>z) lo=z;
    if(lo>w) lo=w;
    if(hi<z) hi=z;
    if(hi<w) hi=w;
    s->lo+=lo;
    s->hi+=hi;
}

static Terms weights(U n, Entry *e, unsigned H) {
    Terms out={0};
    U p[12];
    unsigned a[12], k=e->count;
    int squarefree=1;
    for(unsigned j=0;j<k;j++) {
        p[j]=e->p[j];
        a[j]=e->exponent[j];
        if(a[j]!=1) squarefree=0;
    }
    if(e->rem!=1) {
        p[k]=e->rem;
        a[k]=1;
        k++;
    }
    if(k==1 && squarefree) {
        addlog(&out.prime,1,loglo(n));
        return out;
    }
    if(squarefree && (k&1) && p[k-1]<=n/p[k-1]) {
        int K=0;
        if(k==3) {K=-2; out.triple=1;}
        else {
            U list[4096];
            list[0]=1;
            unsigned cnt=1;
            K=1;
            for(unsigned j=0;j<k;j++) {
                for(unsigned i=0;i<cnt;i++) {
                    U d=list[i]*p[j];
                    list[i+cnt]=d;
                    if(d<n/d) K+=(__builtin_parity(i)^1)?-1:1;
                }
                cnt*=2;
            }
        }
        if(K) addlog(&out.odd,-K,loglo(n));
    }
    unsigned small=0;
    while(small<k && p[small]<=H) small++;
    if(squarefree && small==1) return out;
    /* A signed small divisor d stands for mu(|d|)*|d|. */
    int ds[512]={1}, J=1;
    unsigned count=1;
    for(unsigned j=0;j<small;j++) {
        unsigned prev=count;
        int lim=(int)(H/p[j]);
        for(unsigned i=0;i<prev;i++) {
            int x=ds[i];
            if(x>lim || x < -lim) continue;
            ds[count++]=-x*(int)p[j];
            J+=x>0?-1:1;
        }
    }
    for(unsigned j=0;j<k;j++) {
        unsigned skipped=0;
        if(j<small) {
            U v=H;
            while(v>=p[j]) { v/=p[j]; skipped++; }
        }
        int coeff=(k==1);
        if(a[j]>skipped) {
            coeff-=J*(int)(a[j]-skipped);
            if(j<small) {
                for(unsigned i=0;i<count;i++) {
                    if(ds[i]%(int)p[j]==0) coeff+=(ds[i]>0)?1:-1;
                }
            }
        }
        if(coeff) addlog(&out.C,coeff,p[j]<=MAXPRIME?logs[p[j]]:loglo(p[j]));
    }
    return out;
}

static void print_total(Total t) {
    printf(" %lld %llu %lld %llu",(I)(t.lo>>64),(U)t.lo,(I)(t.hi>>64),(U)t.hi);
}

static unsigned parse(const char *s) {
    unsigned x=0;
    for(;*s;s++) {
        if(*s<'0'||*s>'9'||x>9999) return 0;
        x=10*x+(*s-'0');
    }
    return x;
}

int main(int argc,char **argv) {
    if(argc!=3) return 1;
    unsigned z=parse(argv[1]), H=parse(argv[2]);
    if(z<2||z>100||H<1||H>400) return 2;
    U X=(U)z*z*z*z*z;
    U low=X/2+1;
    if(!(low&1)) low++;
    if(low-2<=H) return 3;
    initialize();
    Total corr={0}, detector={0}, odd={0};
    Terms last={0};
    U first=low-2, twins=0, triples=0, seen=0;
    for(U u=first;u<=X;u+=2*BLOCK) {
        U n=(X-u)/2+1;
        unsigned len=n>BLOCK?BLOCK:(unsigned)n;
        segment(u,len);
        for(unsigned i=0;i<len;i++) {
            Terms t=weights(u+2*(U)i,entry+i,H);
            if(u+2*(U)i!=first) {
                addprod(&corr,last.C,t.C);
                addprod(&detector,last.prime,t.prime);
                addprod(&odd,last.odd,t.odd);
                twins+=last.prime.lo!=0 && t.prime.lo!=0;
                triples+=last.triple && t.triple;
                seen++;
            }
            last=t;
        }
    }
    printf("%u %u %llu %llu %llu",z,H,seen,twins,triples);
    print_total(corr);
    print_total(detector);
    print_total(odd);
    printf("\n");
    return 0;
}

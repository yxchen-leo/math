/* A351871, odd positive cycles. Compile with gcc or clang supporting __int128.
   Run cycle_mod PERIOD [peak lower bound] [minimum term lower bound].
   For any indicated range all pivots are exhaustive. STOP aborts an
   incomplete run. See the accompanying proof for the ordering of branches.
   The initial elimination idea is due to PythonProgrammer77 (LTS #2426686).
   Here a single linear pivot treats both factors, using exact arithmetic
   and no SMT. The choice of the first eligible pivot avoids trying all
   rankings of the entries.
*/
extern int printf(const char *, ...);
extern int atoi(const char *);
extern int fflush(void *);
extern void exit(int);
typedef long long I;
typedef __int128 W;
#define CAP 24
/* Matrix entries and accepted small factors are nonnegative and < 2^55.
   This also bounds sums of <=24 entries and all pair products in int128.
   Cubic products are guarded separately. */
#define LIMIT ((I)1<<55)
static void fail(int line) { printf("STOP at line %d\n",line);exit(2); }
#define require(z) do { if(!(z)) fail(__LINE__); } while(0)
static inline I narrow(W x){ require(x>=0 && x<LIMIT); return (I)x; }
static inline W divide(W x,W y){require(y>0); if(x>=0 && x<((W)1<<63)&& y<((W)1<<63))return (I)x/(I)y;return x/y;}
static inline W times(W x,W y){W z;require(!__builtin_mul_overflow(x,y,&z));return z;}
static inline W plus(W x,W y){W z;require(!__builtin_add_overflow(x,y,&z));return z;}
static inline I gcd(I x,I y){while(y){I r=x%y;x=y;y=r;}return x;}
static inline I max(I x,I y){return x>y?x:y;}
static int n,prev[CAP],pp[CAP];
static I threshold,low, d[CAP], seen[CAP+1], tests,whole,big;
static I deferred,clips,parts=1,partnum=0,splitr=0;
typedef struct {
    int idx[CAP];
    I A[CAP][CAP], B[CAP], K, lo[CAP];
} Table;
static Table levels[CAP+1];

/* A node sent to the arbitrary-precision verifier is printed in full.
   Never interpret such a run as finished until every line has been
   processed. The free coordinates are t->idx[0..r-1]. */
static void defer(Table *t, int r, int line) {
    ++deferred;
    printf("WIDE %d %lld %lld %d %d %lld",n,threshold,low,line,r,t->K);
    for(int j=0;j<r;j++)printf(" %d",t->idx[j]);
    for(int j=0;j<n;j++)printf(" %lld",d[j]);
    for(int j=0;j<n;j++)printf(" %lld",t->lo[j]);
    for(int i=0;i<n;i++){
        for(int j=0;j<r;j++)printf(" %lld",t->A[i][j]);
        printf(" %lld",t->B[i]);
    }
    printf("\n");fflush(0);
}
#define wide_if(x,t,r) do {if(x){defer(t,r,__LINE__);return;}} while(0)

/* U_i bounds threshold*x_i/peak from above. If 1<=l<=d_i then
   l*(x_i-l)<=d_i*(x_i-d_i)=x_{i-1}+x_{i-2}.
   The truncation at 256 weakens the bound and avoids wide arithmetic. */
static int peak_ok(Table *t){
    I x=threshold,y=threshold;
    for(int j=1;j<=n;j++){
        int i=j==n?0:j;
        I l=d[i]?d[i]:t->lo[i];
        if(l>256)l=256;
        I z=(x+y+l-1)/l+l;
        if(i==0 && z<threshold){ ++clips; return 0; }
        x=y;y=z>threshold?threshold:z;
    }
    return 1;
}

/* A linear necessary inequality: c.x + e >= 0 with each x_j at least
   its lower bound and at least one x_j >= m. */
static int possible(Table *t, int r, int a, int b, I add, I m){
    W e=(W)t->B[a]-t->B[b]+(W)t->K*add, slack=-((W)1<<124);
    for(int j=0;j<r;j++){
        I c=t->A[a][j]-t->A[b][j];
        if(c>0)return 1;
        I l=max(low,2*t->lo[t->idx[j]]+1);
        e+=(W)c*l;
        W s=(W)c*(m-l);
        if(s>slack)slack=s;
    }
    return e+slack>=0;
}
/* For any remaining x_j with self coefficient c, k*x_j >= 4*c:
   k*d*x_j >= c*x_j + k*d^2 and (x_j-2*d)^2 >= 0.
   For an even known d_v the ratio x_(v-1)/(x_v-d_v)
   lies between the ratio at the lower corner and its limits
   along the individual positive coordinate directions. */
static int even_hull(Table *t,int r){
    I L[CAP];
    for(int j=0;j<r;j++){
        int i=t->idx[j];
        I c=t->A[prev[i]][j]+t->A[pp[i]][j];
        L[j]=max(max(low,2*t->lo[i]+1),(4*c+t->K-1)/t->K);
        if(L[j]>=LIMIT)return 1;
    }
    for(int i=0;i<n;i++)if(d[i] && !(d[i]&1)){
        int y=prev[i];
        W p=t->B[y],q=(W)t->B[i]-(W)t->K*d[i];
        for(int j=0;j<r;j++){
            p+=(W)t->A[y][j]*L[j];
            q+=(W)t->A[i][j]*L[j];
        }
        if(q<=0)continue;
        W minR=divide(p+q-1,q), maxR=divide(p,q);
        for(int j=0;j<r;j++){
            I a=t->A[y][j],b=t->A[i][j];
            if(!b){if(a)maxR=d[i];continue;}
            I l=(a+b-1)/b,h=a/b;
            if(l<minR)minR=l;
            if(h>maxR)maxR=h;
        }
        if(!(minR&1))minR++;
        if(minR>maxR || minR>=d[i])return 0;
    }
    return 1;
}
static int ok(I k,I a,I b,I m,I f){
    /* k*f*(w-f) <= a*w+b must hold at some w>=max(m,2*f+1).
       Use the equivalent comparison at the smallest such w. */
    W h=(W)k*f-a;
    if(h<=0)return 1;
    I w=max(m,2*f+1);
    return times(h,w)<=plus(times((W)k*f,f),b);
}
static I bound(I k,I a,I b,I m){
    W H=divide(2*((W)a*m+b),(W)k*m);
    if(H>=LIMIT-1)return -1;
    I h=(I)H;
    if(ok(k,a,b,m,h))return h;
    I l=0;
    while(l+1<h){
        I f=(h+l)/2;
        if(ok(k,a,b,m,f))l=f;else h=f;
    }
    return l;
}
static W widegcd(W x,W y){
    while(y){W r=x%y;x=y;y=r;if(x<LIMIT)return gcd((I)x,(I)y);}
    return x;
}
static void replay_wide(Table *t,W w){
    wide_if(w>=((W)1<<69),t,1);
    W x[CAP];
    for(int i=0;i<n;i++){
        W num=t->A[i][0]*w+t->B[i];
        W v=divide(num,t->K);
        if(v*t->K!=num || v<low || !(v&1) || v<2*d[i]+1)return;
        x[i]=v;
        if(v>x[0])return;
    }
    for(int i=0;i<n;i++){
        W u=x[prev[i]],v=x[pp[i]],g=widegcd(u,v);
        if(x[i]!=g+(u+v)/g)return;
    }
    printf("ODD CYCLE above 55 bits\n");defer(t,1,__LINE__);exit(1);
}
static void replay(Table *t,I w){
    I x[CAP];
    for(int i=0;i<n;i++){
        W num=(W)t->A[i][0]*w+t->B[i];
        W v=divide(num,t->K);
        if(v*t->K!=num || v<low || !(v&1) || v<2*d[i]+1)return;
        if(v>=LIMIT){replay_wide(t,w);return;}
        x[i]=(I)v;
        if(x[i]>x[0])return;
    }
    ++whole;
    for(int i=0;i<n;i++){
        I u=x[prev[i]],v=x[pp[i]],g=gcd(u,v);
        if(x[i]!=g+(u+v)/g)return;
    }
    printf("ODD CYCLE");
    for(int i=0;i<n;i++)printf(" %lld",x[i]);
    printf("\n");fflush(0);exit(1);
}
/* Combine w = R mod M with p*w+q = 0 mod N. Values whose
   modulus does not fit can be omitted (only weakens pruning). */
static I invmod(I a,I n) {
    I x=1,y=0,u=a,v=n;
    while(v){I b=u/v,r=u-v*b,z=x-y*b; x=y;y=z;u=v;v=r;}
    require(u==1);
    return x<0?x+n:x;
}
static I mulmod(I a,I b,I m){
    return !a||b<((I)1<<62)/a ? a*b%m : (I)(((W)a*b)%m);
}
static int combine(I *R,I *M,I p,I q,I N){
    I a=mulmod(*M,p,N),b=(mulmod(*R,p,N)+q%N)%N;
    I g=gcd(a,N);
    if(b%g)return 0;
    I J=N/g;
    if(J==1||(W)J*(*M)>=LIMIT)return 1;
    I x=mulmod(invmod(a/g,J),(J-b/g)%J,J);
    *R+=(*M)*x;*M*=J;
    return 1;
}
static void last(Table *t,int i,I lb,I ub,I a,I b,I m){
    I k=t->K;
    m=max(m,max(2*lb+1,(4*a+k-1)/k));
    wide_if(m>=LIMIT,t,1);
    int j=prev[i],h=pp[i];
    W det=(W)t->A[j][0]*t->B[h]-(W)t->A[h][0]*t->B[j];
    if(!det){
        /* The two inputs are proportional for every w. Their reduced
           sum q is fixed. The parity of q determines which bound to use. */
        I z=gcd(t->A[j][0],t->A[h][0]);
        require(z>0);
        I q=a/z;
        if(q%2!=0)return;
        if(ub>q)ub=q;
    }
    /* For each already known even d_j, x_{j-1}/(x_j-d_j)
       is an odd integer. In particular d_j=2 gives an exact equality. */
    for(int v=0;v<n;v++)if(d[v]==2){
        I c=t->A[v][0]-t->A[prev[v]][0];
        I b0=t->B[prev[v]]-t->B[v]+2*k;
        if(!c){if(b0)return;continue;}
        if(b0%c || b0/c<m)return;
        if(b0/c>=LIMIT)replay_wide(t,b0/c);
        else replay(t,(I)(b0/c));
        return;
    }
    /* Any assigned even factor f is the reduced sum. The ratio of
       its second input to the complementary factor is a positive odd
       integer below f. With a single free variable the ratio varies
       monotonically between its value at m and its limit. */
    int best=-1; I start=0,end=0,work=ub-lb+1;
    for(int v=0;v<n;v++)if(d[v] && !(d[v]&1)){
        int y=prev[v];
        I p=t->A[y][0],q=t->B[y],s=t->A[v][0];
        W e=(W)t->B[v]-(W)k*d[v];
        require(s>0);
        W init=(W)p*m+q,base=(W)s*m+e;
        require(base>0);
        W l1=divide(init+base-1,base),l2=divide((W)p+s-1,s);
        W h1=divide(init,base),h2=divide(p,s);
        W L=l1<l2?l1:l2,U=h1>h2?h1:h2;
        if(U>=d[v])U=d[v]-1;
        if(!(L&1))L++;
        if(L>U)return;
        /* Test proportionality without multiplying three large numbers. */
        if(p% s==0 && p/s<d[v] && times(e,p/s)==q)continue;
        if((U-L)/2+1<work && (U-L)/2<500){
            best=v;work=(I)((U-L)/2+1);start=(I)L;end=(I)U;
        }
    }
    if(best>=0){
        int y=prev[best];
        W e=(W)t->B[best]-(W)k*d[best];
        for(I h0=start;h0<=end;h0+=2){
            W c=(W)t->A[y][0]-(W)h0*t->A[best][0];
            W b0=plus(times(h0,e),-t->B[y]);
            if(!c){require(b0!=0);continue;}
            if(b0%c || b0/c<m)continue;
            if(b0/c>=LIMIT)replay_wide(t,b0/c);
            else replay(t,(I)(b0/c));
        }
        return;
    }
    /* A large interval is split at f0. Before f0 enumerate f.
       From f0 up, w=f+(a*f+b)/(k*f-a) <= ub+(a*f0+b)/(k*f0-a).
       Enumerate only w in the combined congruence class. */
    if(ub-lb>128){
        I R=1,M=2;
        for(int v=0;v<n;v++)if(d[v]>1 && (d[v]&1) && (W)k*d[v]<LIMIT){
            int y=prev[v];
            if(!combine(&R,&M,t->A[y][0],t->B[y],k*d[v]))return;
            if(M>1000000000000000LL)break;
        }
        I range=ub-lb+1, skip=0;
        while(skip<range){
            I f0=lb+skip;
            W h=(W)k*f0-a;
            require(h>0);
            W top=ub+divide((W)a*f0+b,h);
            if(top<LIMIT && (top<m || divide(top-m,M)<=1+skip/8)){
                I w=R;
                if(w<m)w+=((m-w+M-1)/M)*M;
                for(;w<=top;w+=M)replay(t,w);
                ub=f0-1;
                if(ub<lb)return;
                break;
            }
            skip=skip?2*skip:1;
        }
    }
    /* When d is odd it is the gcd. When it is even its complement
       is the gcd. In either case the true gcd divides det/K. */
    if(det && ub-lb>1000){
        W T=det>0?det:-det;
        require(T%k==0);
        T/=k;
        if(T<LIMIT && T<(W)(ub-lb)*(ub-lb)/9){
            I C=(I)T;
            for(I e=1;e*e<=C;e++)if(C%e==0){
                for(int rev=0;rev<2;rev++){
                    I g=rev?C/e:e;
                    if(!(g&1))continue;
                    W H=(W)k*g-a;
                    if(H<=0)continue;
                    W numerator=(W)a*g+b;
                    if(numerator%H)continue;
                    W q=numerator/H;
                    if((q&1)||q<2)continue;
                    W d0=q<g?q:g;
                    if(d0<lb || d0>ub || q+g<m)continue;
                    if(q+g>=LIMIT){replay_wide(t,q+g);continue;}
                    d[i]=narrow(d0);replay(t,(I)(q+g));d[i]=0;
                }
            }
            return;
        }
    }
    wide_if(ub-lb>5000000,t,1);
    for(I f=lb;f<=ub;f++){
        ++tests;
        W H=(W)k*f-a;
        require(H>0);
        W num=plus(b,times((W)f*f,k));
        W w=divide(num,H);
        if(w*H!=num || w<m || w<2*f+1 || !(w&1))continue;
        if(w>=LIMIT){
            W trueg=(f&1)?(W)f:w-f;
            if(det && (det/k)%trueg!=0){require(det%k==0);continue;}
            replay_wide(t,w);continue;
        }
        I y=(I)w;
        W l=(W)t->A[j][0]*y+t->B[j];
        I g=(f&1)?f:y-f;
        W prod=(W)g*k;
        if(divide(l,prod)*prod!=l)continue;
        d[i]=f;
        replay(t,y);
        d[i]=0;
    }
}
/* Optional exact pruning when only X,Y are free. It never accepts a
   candidate. False means the next elimination is arithmetically
   impossible. Every unsupported size falls through to normal search. */
typedef struct { I x,y,c; W p,q; } Projection;
typedef struct {
    I a,b,c,k,L,ylo;
    Projection both,block,left;
    int on;
} Fast;
static I fast_yes,fast_no,fast_large,testedY;
static int project(Projection *s,I x,I y,I c,Fast *v){
    W p=(W)x*v->b-(W)y*v->a,q=(W)x*v->c-(W)c*v->a;
    if(p%v->k || q%v->k)return 0;
    s->p=p/v->k; s->q=q/v->k;s->x=x;s->y=y;s->c=c;
    W cap=((W)1<<84);
    return -cap<s->p && s->p<cap && -cap<s->q && s->q<cap;
}
static void prepare2(Table *t,int u,I fmax,Fast *v){
    v->on=0;
    if(fmax>=(1<<29) || t->K>=((I)1<<32))return;
    int i=t->idx[u],j=t->idx[1-u],a=prev[i],b=pp[i],e=prev[j],q=pp[j];
    v->a=t->A[a][u]+t->A[b][u];
    v->b=t->A[a][1-u]+t->A[b][1-u];
    v->c=t->B[a]+t->B[b];
    v->k=t->K;
    v->ylo=t->lo[j];
    if(!project(&v->left,t->A[a][u],t->A[a][1-u],t->B[a],v))return;
    if(!project(&v->both,t->A[e][u]+t->A[q][u],t->A[e][1-u]+t->A[q][1-u],t->B[e]+t->B[q],v))return;
    /* Combine a necessary congruence for every selected odd d:
       the sum of x_(j-1) * (L/d_j) is a multiple of L.
       Work with the three coefficients modulo K*L. */
    I L=1;
    for(int z=0;z<n;z++)if(d[z]>1 && (d[z]&1) && d[z]<(1<<24)){
        I nl=L/gcd(L,d[z])*d[z];
        if(nl<(1<<24))L=nl;
    }
    W x=0,y=0,c=0;
    for(int z=0;z<n;z++)if(d[z]>1 && L%d[z]==0){
        int l=prev[z];I mul=L/d[z];
        x+=(W)t->A[l][u]*mul;
        y+=(W)t->A[l][1-u]*mul;
        c+=(W)t->B[l]*mul;
    }
    v->L=L;
    I m=L*t->K;
    if(!project(&v->block,(I)(x%m),(I)(y%m),(I)(c%m),v))return;
    v->on=1;
}

static inline W pp1(Projection *p,I f){return p->p+(W)p->y*f;}
static inline W pp0(Projection *p,I f){return p->q+((W)p->x*f+p->c)*f;}
static inline int square_pos(W z,I high){
    if(z<0)return 0;
    I a=(I)(z%63);
    const unsigned long long bits=288872697407275667ULL;
    if(!(bits>>a&1))return 0;
    I lo=0;
    while(lo<high){
        I md=(lo+high)/2;
        if((W)md*md<z)lo=md+1;
        else high=md;
    }
    return (W)lo*lo==z;
}
static inline int candidateY(I Y,I A,W B,I H){
    ++testedY;
    W num=(W)A*Y+B;
    W val=divide(num,H);
    if(val*H!=num || (val&1))return 0;
    return square_pos((W)Y*Y-4*val,Y);
}
/* Intersect linear congruence with odd Y in one Euclidean pass. */
static inline int odd_residue(W P,W Q,I N,I *R,I *M){
    I a=(I)(P%N),b=(I)(Q%N);
    b+=a;if(b>=N)b-=N;
    a+=a;if(a>=N)a-=N;
    I x=1,y=0,u=a,v=N;
    while(v){
        I k=u/v,r=u-v*k,z=x-y*k;
        x=y;y=z;u=v;v=r;
    }
    if(b%u)return 0;
    I J=N/u;
    if(x<0)x+=J;
    I t=mulmod(x,(J-b/u)%J,J);
    *R=2*t+1;*M=2*J;
    return 1;
}
/* G(Y-G)=(AY+B)/H. On the feasible interval Y>=2G+1,
   Y=G+(AG+B)/(HG-A) is decreasing as G increases. */
static inline int possible2(Fast *v,I f){
    W hw=(W)v->k*f-v->a, aw=pp1(&v->both,f),bw=pp0(&v->both,f);
    if(hw<=0 || aw<0 || bw<0 || hw>=LIMIT || aw>=LIMIT || bw>=((W)1<<119))return 1;
    I H=(I)hw,A=(I)aw; W B=bw;
    I G=max(A/H+1,v->ylo);
    if(G>=LIMIT)return 1;
    I minY=max(max(low,2*G+1),(4*A+H-1)/H);
    W bin=(W)H*G-A;
    W top=G+divide((W)A*G+B,bin);
    if(top<minY)return 0;
    /* X=(b Y+c+K f^2)/H is odd. Add its congruence and
       twice the block congruence at the common modulus 2*H*L. */
    I L=v->L;
    if((W)2*H*L>=LIMIT)L=1;
    I N=2*H*L;
    W lin=(L==v->L ? 2*pp1(&v->block,f):0)+(W)L*v->b;
    W con=(L==v->L ? 2*pp0(&v->block,f):0)+(W)L*((W)v->k*f*f+v->c-H);
    if(lin<0 || con<0)return 1;
    if((f&1) && (W)N*f<LIMIT){
        /* For odd f the last predecessor is divisible by f.
           Adding its numerator gives a necessary congruence even
           if f and L are not coprime. */
        W u=pp1(&v->left,f),w=pp0(&v->left,f);
        if(u<0 || w<0)return 1;
        I Rf=H*f;
        lin=(lin%N)*f+(W)(2*L)*(u%Rf);
        con=(con%N)*f+(W)(2*L)*(w%Rf);
        N*=f;
    }
    I R=1,M=2;
    if(!odd_residue(lin,con,N,&R,&M))return 0;
    I y=R;
    if(y<minY)y+=((minY-y+M-1)/M)*M;
    if(y>top)return 0;
    if(top>=(W)y+6*M){
        /* Try a small number of G values at the upper end of Y. */
        for(int it=0;it<18;it++){
            W den=(W)H*G-A, num=(W)A*G+B;
            W q=divide(num,den);
            W y0=G+q;
            if(y0<y || y0<=2*G)return 0;
            if(top>=LIMIT || y0>=LIMIT)return 1;
            if(q*den==num && (I)y0%M==R)return 1;
            G++;
            top=y0;
            if(top<(W)y+6*M)break;
        }
        if(top>=(W)y+6*M){++fast_large;return 1;}
    }
    if(top>=LIMIT)return 1;
    for(;y<=top;y+=M)if(candidateY(y,A,B,H))return 1;
    return 0;
}

/* Necessary residues for the last two unknown letters. Work only
   over primes at which the current denominator is invertible. */
typedef unsigned long long Mask;
typedef struct { int root[64],inv[64]; } Field;
static Field fields[64];
static int primes2[]={3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61};
static I modskips,modkills;
typedef struct { int p; Mask bits[2]; } Wheel;
static int wheel2(Table *t,int j,I width,Wheel *w){
    int count=0,i=t->idx[j],l=t->idx[1-j];
    if(width<20)return 0;
    for(int idx=0;idx<17;idx++){
        int p=primes2[idx];
        if(width<(I)p*5)break;
        if(!(t->K%p))continue;
        int chosen=-1;
        for(int z=0;z<n;z++)if((d[z]&1) && d[z]%p==0){chosen=z;break;}
        if(chosen<0 && (p>3 || width<50))continue;
        Field *f=&fields[p];
        if(!f->inv[1]){
            for(int v=0;v<p;v++)f->root[v]=-1;
            for(int v=0;v<p;v++){
                f->root[v*v%p]=v;
                if(v)f->inv[v]=(int)invmod(v,p);
            }
        }
        int A[CAP],B[CAP],C[CAP],D[CAP],X[CAP];
        int inv=f->inv[t->K%p];
        for(int z=0;z<n;z++){
            A[z]=(int)(t->A[z][j]%p)*inv%p;
            B[z]=(int)(t->A[z][1-j]%p)*inv%p;
            C[z]=(int)(t->B[z]%p)*inv%p;
            D[z]=(int)(d[z]%p);
        }
        /* When p divides an assigned odd factor both predecessors
           are zero mod p. Pick one nontrivial linear constraint. */
        int row=-1;
        if(chosen>=0)for(int u=0;u<2;u++){
            int v=u?pp[chosen]:prev[chosen];
            if(A[v]||B[v])row=v;
            else if(C[v])return -1;
        }
        Mask R0=0,R1=0,all=((Mask)1<<p)-1;
        int total=row<0?p*p:p;
        for(int t0=0;t0<total;t0++){
            int x,y;
            if(row<0){x=t0/p;y=t0%p;}
            else if(A[row]){
                y=t0;
                x=(p-(B[row]*y+C[row])%p)*f->inv[A[row]]%p;
            }else{
                x=t0;
                y=(p-C[row])*f->inv[B[row]]%p;
            }
            for(int z=0;z<n;z++)X[z]=(A[z]*x+B[z]*y+C[z])%p;
            int good=1;
            for(int z=0;z<n;z++)if(d[z]){
                int common=(!X[prev[z]] && !X[pp[z]]);
                int divides=(d[z]&1)?!D[z]:X[z]==D[z];
                if(common!=divides){good=0;break;}
            }
            if(!good)continue;
            int s=X[prev[l]]+X[pp[l]];
            if(f->root[(y*y+8*p-4*s)%p]<0)continue;
            int h=X[prev[i]],k=X[pp[i]];
            int r=f->root[(x*x+8*p-4*(h+k))%p];
            if(r<0)continue;
            int c=(x+r)*f->inv[2]%p,other=(x+p-c)%p,common=!h && !k;
            if((!c)==common)R1|=(Mask)1<<c;
            if((!other)==common)R0|=(Mask)1<<c;
            if((!other)==common)R1|=(Mask)1<<other;
            if((!c)==common)R0|=(Mask)1<<other;
            if(R0==all && R1==all)break;
        }
        if(!R0 && !R1)return -1;
        if(R0==all && R1==all)continue;
        w[count].p=p;w[count].bits[0]=R0;w[count].bits[1]=R1;count++;
    }
    return count;
}
static inline int wheel_pass(Wheel *w,int count,I f){
    for(int j=0;j<count;j++)if(!((w[j].bits[f&1]>>(f%w[j].p))&1))return 0;
    return 1;
}
/* A block ending at an assigned odd letter h>1 has fixed predecessors
   modulo h. For each known letter on the way back, write x_{i-1}=g*r
   and x_i=g+q where gcd(r,q)=1. Hence m=gcd(h,g) divides x_{i-1}
   and gcd(x_{i-1}/m,h/m,q)=1. For small even d=q we can test r too.
   All input residues and factors are below 2^55. */
static I backrej,backtests,backforced;
static int backward_pass(int added){
    ++backtests;
    for(int a=added;;){
        I h=d[a];
        if(!h)break;
        if(h>1 && (h&1)){
            I y=0,z=0; /* x_(j-1), x_j, first j=a-1 */
            int j=prev[a];
            while(j!=a && d[j]){
                I f=d[j];
                I other=(z+h-f%h)%h;
                I g=(f&1)?f:other,q=(f&1)?other:f;
                I m=gcd(h,g);
                if(y%m || gcd(gcd(y/m,h/m),q)!=1)return 0;
                if(!(f&1) && f<64 && h/m>=f){
                    I r=mulmod(y/m,invmod(g/m,h/m),h/m);
                    if(!r || r>=f || gcd(r,f)!=1)return 0;
                }
                I v=mulmod(f,other,h);
                z=y;
                y=(v>=y?v-y:v+h-y);
                j=prev[j];
            }
        }
        a=(a+1)%n;
        if(a==added)break;
    }
    return 1;
}

static void solve(int r){
    Table *t=&levels[r],*u=&levels[r-1];
    I k=t->K,m=low;
    ++seen[r];
    if(r==splitr && (seen[r]-1)%parts!=partnum)return;
    if(r>=2 && !peak_ok(t))return;
    if(r>=2 && r<=5 && !even_hull(t,r))return;
    for(int i=0;i<n;i++){
        I target=max(low,2*(d[i]?d[i]:t->lo[i])+1);
        if(!i)target=max(target,threshold);
        W num=(W)k*target-t->B[i];
        if(num>0){
            I a=0;for(int j=0;j<r;j++)a+=t->A[i][j];
            require(a>0);
            W targetw=divide(num+a-1,a);
            wide_if(targetw>=LIMIT,t,r);
            m=max(m,(I)targetw);
        }
    }
    for(int i=0;i<n;i++){
        if(i && !possible(t,r,0,i,0,m))return;
        if(d[i] && !(d[i]&1)) {
            if(!possible(t,r,prev[i],i,d[i],m) || !possible(t,r,pp[i],i,d[i],m))return;
        }
    }
    /* At each odd pivot d[i] divides both predecessors. As each
       remaining input is odd, the following linear congruences must
       be individually solvable. */
    if(r<=5)for(int i=0;i<n;i++)if(d[i]>1 && (d[i]&1)){
        int v=prev[i];
        W M=(W)k*d[i];
        if(M<LIMIT){
            I mod=(I)M;
            I b=t->B[v];
            for(int j=0;j<r;j++){
                b+=t->A[v][j];
                mod=gcd(mod,2*t->A[v][j]);
            }
            if(b%mod)return;
        }
    }
    /* Each free coordinate X_j has k*X_j >= 4*self. */
    for(int j=0;j<r;j++){
        int z=t->idx[j];
        I s=t->A[prev[z]][j]+t->A[pp[z]][j];
        if((4*s+k-1)/k>=LIMIT){defer(t,r,__LINE__);return;}
        m=max(m,(4*s+k-1)/k);
    }
    I lower[CAP];for(int i=0;i<n;i++)lower[i]=t->lo[i];
    for(int v=0;v<r;v++){
        int i=t->idx[v],y=prev[i],x=pp[i];
        if(r==n && i!=0)break;
        I a=0,b=t->B[y]+t->B[x],c=t->A[y][v]+t->A[x][v];
        for(int j=0;j<r;j++)a+=t->A[y][j]+t->A[x][j];
        I lb=max(t->lo[i],c/k+1),ub=bound(k,a,b,m);
        wide_if(ub<0,t,r);
        if(r==n)ub=1;
        if(d[y] && !(d[y]&1) && d[y]<10000000){
            I lim=d[y]*(d[y]-1);
            if(ub>lim)ub=lim;
        }
        if(lb>ub)continue;
        if(ub>big)big=ub;
        if(r==1){last(t,i,lb,ub,a,b,m);return;}
        for(int j=0;j<n;j++)u->lo[j]=lower[j];
        lower[i]=narrow(ub+1);
        for(int j=0;j<r;j++)if(j!=v)u->idx[j-(j>v)]=t->idx[j];
        Wheel wh[17];int count=0;
        if(r==2){count=wheel2(t,v,ub-lb+1,wh);if(count<0){modkills+=ub-lb+1;continue;}}
        Fast vv={0};
        if(r==2)prepare2(t,v,ub,&vv);
        for(I f=lb;f<=ub;f++){
            if(count && !wheel_pass(wh,count,f)){modskips++;continue;}
            if(vv.on){if(!possible2(&vv,f)){fast_no++;continue;}else fast_yes++;}
            if(f==2 && d[y]==1)continue;
            int fwd=(i+1)%n;
            if(!(f&1) && f<10000000 && max(t->lo[fwd],d[fwd])>f*(f-1))continue;
            if(f==1 && d[(i+1)%n]==2)continue;
            d[i]=f;int can=backward_pass(i);d[i]=0;
            if(!can){++backrej;continue;}
            W H0=(W)k*f-c;
            wide_if(H0>=LIMIT,t,r);
            I H=(I)H0;
            require(H>0);
            W beta0=plus(b,times((W)k*f,f));
            wide_if(beta0>=LIMIT,t,r);
            I beta=(I)beta0;
            u->K=H;
            for(int h=0;h<n;h++){
                I mult=t->A[h][v];
                W nb=(W)t->B[h]*H+(W)mult*beta;
                W q0=divide(nb,k);
                wide_if(q0>=LIMIT,t,r);
                u->B[h]=(I)q0;
                require((W)u->B[h]*k==nb);
                for(int j=0;j<r;j++)if(j!=v){
                    W z=(W)t->A[h][j]*H+(W)mult*(t->A[x][j]+t->A[y][j]);
                    W val0=divide(z,k);
                    wide_if(val0>=LIMIT,t,r);
                    I val=(I)val0;
                    require((W)val*k==z);
                    u->A[h][j-(j>v)]=val;
                }
            }
            d[i]=f;
            solve(r-1);
            d[i]=0;
        }
    }
}
int main(int argc,char **argv){
    if(argc<2)return 2;
    n=atoi(argv[1]);threshold=argc>=3?atoi(argv[2]):1;low=argc>=4?atoi(argv[3]):9;
    require(3<=n && n<=CAP && 1<=low && 1<=threshold && (threshold>=11 || low>=9));
    Table *t=&levels[n];t->K=1;
    for(int i=0;i<n;i++){
        prev[i]=(i+n-1)%n;pp[i]=(i+n-2)%n;
        t->idx[i]=i;t->A[i][i]=1;t->lo[i]=1;
    }
    t->lo[1]=3;t->lo[2]=3;
    if(argc>=7){splitr=atoi(argv[4]);parts=atoi(argv[5]);partnum=atoi(argv[6]);}
    require(0<=splitr && splitr<=n && 1<=parts && 0<=partnum && partnum<parts);
    solve(n);
    printf("BACK tested=%lld pruned=%lld forced=%lld\n",backtests,backrej,backforced);
    printf("MOD kill=%lld skip=%lld\n",modkills,modskips);
    printf("FAST yes=%lld no=%lld large=%lld tests=%lld\n",fast_yes,fast_no,fast_large,testedY);
    printf("end period=%d peak>=%lld low>=%lld split=%lld part=%lld/%lld deferred=%lld clips=%lld nodes",n,threshold,low,splitr,partnum,parts,deferred,clips);
    for(int i=n;i>0;i--)printf(" %lld",seen[i]);
    printf(" maxBound=%lld tested=%lld integral=%lld\n",big,tests,whole);
    return 0;
}

/*
 * Continuous four-variable inequalities for the tilted four-representation
 * proof. Exact integer interval arithmetic. Requires GCC or clang, 64-bit
 * long long, signed __int128 and arithmetic right shift.
 * Run with tilt_rows.txt on stdin. Optional arguments: first row, last row,
 * minimum r, maximum r (inclusive; the first row is numbered zero).
 */
#ifndef MINIMAL_CRT
#include <stdio.h>
#include <stdlib.h>
#else
extern int printf(const char*,...);
extern int scanf(const char*,...);
extern int fflush(void*);
extern int atoi(const char*);
extern void exit(int);
#endif

typedef long long I;
typedef __int128 Wide;
typedef struct {I l,u;} Interval;
#define ensure(test) do {if(!(test)){printf("ERROR %d: %s\n",__LINE__,#test);fflush(0);exit(1);}}while(0)
enum {BITS=39, CACHED=15, NUM=18};
#define ONE (1LL<<BITS)
#define EXACT(n) ((Interval){(n),(n)})
#define INT(n) EXACT(ONE*(n))
static I minI(I a,I b){return a<b?a:b;}
static I maxI(I a,I b){return a>b?a:b;}
static I cast(Wide z){I w=(I)z;ensure((Wide)w==z);return w;}
static I plus(I a,I b){I z;ensure(!__builtin_add_overflow(a,b,&z));return z;}
static I minus(I a,I b){I z;ensure(!__builtin_sub_overflow(a,b,&z));return z;}
static Interval add(Interval a,Interval b){return (Interval){plus(a.l,b.l),plus(a.u,b.u)};}
static Interval sub(Interval a,Interval b){return (Interval){minus(a.l,b.u),minus(a.u,b.l)};}
static Interval neg(Interval a){return sub(INT(0),a);}
static Interval times(Interval a,I k){
    I l=cast((Wide)a.l*k),u=cast((Wide)a.u*k);
    return k>=0?(Interval){l,u}:(Interval){u,l};
}
static I down(I x,I y){return cast(((Wide)x*y)>>BITS);}
static I up(I x,I y){return cast((((Wide)x*y)+(ONE-1))>>BITS);}
static Interval mul(Interval a,Interval b){
    if(a.l>=0){
        if(b.l>=0)return (Interval){down(a.l,b.l),up(a.u,b.u)};
        if(b.u<=0)return (Interval){down(a.u,b.l),up(a.l,b.u)};
        return (Interval){down(a.u,b.l),up(a.u,b.u)};
    }
    if(a.u<=0){
        if(b.l>=0)return (Interval){down(a.l,b.u),up(a.u,b.l)};
        if(b.u<=0)return (Interval){down(a.u,b.u),up(a.l,b.l)};
        return (Interval){down(a.l,b.u),up(a.l,b.l)};
    }
    if(b.l>=0)return (Interval){down(a.l,b.u),up(a.u,b.u)};
    if(b.u<=0)return (Interval){down(a.u,b.l),up(a.l,b.l)};
    return (Interval){minI(down(a.l,b.u),down(a.u,b.l)),maxI(up(a.l,b.l),up(a.u,b.u))};
}
static Interval square(Interval a){
    if(a.l>=0)return (Interval){down(a.l,a.l),up(a.u,a.u)};
    if(a.u<=0)return (Interval){down(a.u,a.u),up(a.l,a.l)};
    return (Interval){0,maxI(up(a.l,a.l),up(a.u,a.u))};
}
static I quo(Wide n,I d){return cast((n<0?n-d+1:n)/d);}
static Interval divide(Interval a,I d){
    ensure(d>0);
    return (Interval){quo(a.l,d),cast(-(Wide)quo(-(Wide)a.u,d))};
}
static Interval inv(Interval a){
    ensure(a.l>0);
    Wide w=(Wide)ONE*ONE;
    return (Interval){cast(w/a.u),cast((w+a.l-1)/a.l)};
}
static Interval ratio(Interval a,Interval b){return mul(a,inv(b));}
static Interval fraction(I n,I d){
    ensure(d>0);
    Wide w=(Wide)n*ONE;
    return (Interval){quo(w,d),cast(-(Wide)quo(-w,d))};
}
static Interval cap(Interval a,I l,I u){
    a.l=maxI(a.l,l);a.u=minI(a.u,u);ensure(a.l<=a.u);return a;
}

static Interval exp_raw(I x){
    ensure(x>=-6*ONE && x<=6*ONE);
    Interval z=divide(EXACT(x),16),v=INT(1);
    for(I k=12;k>0;k--)v=add(INT(1),divide(mul(z,v),k));
    /* |z|<=3/8. The omitted tail is below 2^-39. */
    v=add(v,(Interval){-1,1});
    for(int k=0;k<4;k++)v=square(v);
    return v;
}

static Interval exp_table[(12<<CACHED)+1];
static Interval exponential(I x){
    ensure(x>=-6*ONE && x<=6*ONE);
    if(x% (ONE>>CACHED))return exp_raw(x);
    int i=(int)((x+6*ONE)>>(BITS-CACHED));
    if(exp_table[i].l==0)exp_table[i]=exp_raw(x);
    return exp_table[i];
}

/* Log evaluated by 2*atanh((x-1)/(x+1)) with 1<=x<=2. */
static Interval log2_bounds;
static Interval log_unit(Interval x){
    ensure(x.l>=ONE && x.u<=2*ONE);
    Interval v=ratio(sub(x,INT(1)),add(x,INT(1)));
    Interval w=square(v),y=fraction(1,25);
    for(int i=23;i>=1;i-=2)y=add(fraction(1,i),mul(y,w));
    return add(times(mul(v,y),2),(Interval){0,1});
}
static Interval log_raw(I x){
    ensure(x>0);
    int k=0;
    while(x<ONE){x=plus(x,x);k--;}
    while(k>=0 && (x>>k)>=2*ONE)k++;
    Interval u=k<=0?EXACT(x):divide(EXACT(x),1LL<<k);
    return add(log_unit(u),times(log2_bounds,k));
}
static Interval logarithm(Interval x){
    return (Interval){log_raw(x.l).l,log_raw(x.u).u};
}

typedef struct {
    I y;
    Interval e[2],power[2][4];
} Point;

static Point point(I y){
    Point p;p.y=y;
    for(int j=0;j<2;j++){
        I z=j?-y:y;
        p.e[j]=exponential(z);
        p.power[j][0]=p.e[j];
        for(int k=1;k<=3;k++)p.power[j][k]=mul(p.power[j][k-1],EXACT(z));
    }
    return p;
}

/* Constants and the coefficients for the current cardinality. */
static int r;
static Interval A,B,b,c,d,h;
static I count[32],leaves[32],corners[32],total,done;
static int deepest;
static void setrow(I *row,int m){
    r=m;
    Interval t=fraction(row[0],1000000000);
    A=fraction(row[1],1000000000);
    B=(Interval){divide(times(t,21),25).l,t.u};
    Interval u=fraction(row[7+3*r],1000000000);
    Interval v=fraction(row[8+3*r],1000000000);
    Interval w=fraction(row[9+3*r],1000000000);
    h=times(mul(t,add(w,fraction(row[22],1000000000))),r);
    b=add(v,fraction(row[23],4000000000LL));
    c=divide(sub(u,v),r);
    d=ratio(fraction(row[24],16000000000LL),t);
}

/* A lower bound on r times the proposed excess at a vertex.
 * h + b sum y_i^2 + c (sum y_i)^2 + d sum y_i^4
 * minus the symmetrized H, J, K expression.
 */
static Interval vertex(Point **p){
    I ysum=0;
    Interval y2=INT(0),y4=INT(0);
    for(int i=0;i<r;i++){
        ysum=plus(ysum,p[i]->y);
        Interval z=square(EXACT(p[i]->y));
        y2=add(y2,z);y4=add(y4,square(z));
    }
    Interval out=add(add(h,mul(c,square(EXACT(ysum)))),add(mul(b,y2),mul(d,y4)));
    Interval H=INT(0),J=INT(0),K=INT(0);
    for(int j=0;j<2;j++){
        Interval w[4]={INT(0),INT(0),INT(0),INT(0)};
        for(int i=0;i<r;i++)
            for(int k=0;k<4;k++)w[k]=add(w[k],p[i]->power[j][k]);
        Interval l=logarithm(w[0]);
        H=add(H,sub(mul(l,w[0]),w[1]));
        J=add(J,sub(mul(l,w[1]),w[2]));
        K=add(K,add(sub(mul(sub(INT(1),l),w[2]),mul(ratio(w[1],w[0]),w[1])),w[3]));
    }
    return sub(out,add(divide(add(mul(A,H),K),2),mul(B,J)));
}

/* Sum of positive upper bounds on the pure second derivatives.
 * Each exponential is enclosed by monotonicity. */
static I curvature(Point p[][2]){
    I M[4];
    for(int i=0;i<r;i++){
        Interval z={p[i][0].y,p[i][1].y};
        M[i]=add(times(add(b,c),2),times(mul(d,square(z)),12)).u;
    }
    for(int j=0;j<2;j++){
        Interval W=INT(0),X=INT(0),Y=INT(0);
        Interval z[4],w[4];
        I l=6*ONE,u=-6*ONE;
        for(int i=0;i<r;i++){
            z[i]=(Interval){p[i][0].y,p[i][1].y};
            if(j)z[i]=neg(z[i]);
            w[i]=(Interval){p[i][j].e[j].l,p[i][1-j].e[j].u};
            W=add(W,w[i]);
            X=add(X,mul(w[i],z[i]));
            Y=add(Y,mul(w[i],square(z[i])));
            l=minI(l,z[i].l);u=maxI(u,z[i].u);
        }
        Interval invW=inv(W),logW=logarithm(W);
        Interval mu=cap(mul(X,invW),l,u);
        Interval nu=cap(mul(Y,invW),0,36*ONE);
        Interval av=add(sub(A,nu),times(mul(B,mu),2));
        for(int i=0;i<r;i++){
            Interval x=z[i],a=cap(mul(w[i],invW),0,ONE);
            Interval ell=cap(sub(logW,x),0,14*ONE);
            Interval D=sub(x,mu);
            Interval U=add(sub(A,square(x)),times(mul(B,x),2));
            Interval g=mul(sub(add(ell,times(a,2)),INT(2)),U);
            g=add(g,mul(sub(INT(1),a),av));
            g=add(g,times(mul(sub(add(ell,a),INT(1)),sub(B,x)),4));
            g=add(g,sub(add(INT(1),times(D,2)),times(ell,2)));
            g=add(g,mul(sub(INT(1),times(a,2)),square(add(D,INT(1)))));
            M[i]=minus(M[i],divide(mul(w[i],g),2).l);
        }
    }
    I all=0;
    for(int i=0;i<r;i++)all=plus(all,maxI(0,M[i]));
    return all;
}

static int check_box(const I *x,I width,int k){
    Point p[4][2];
    for(int i=0;i<r;i++){
        p[i][0]=point(x[i]);
        p[i][1]=point(x[i]+width);
    }
    I sum=curvature(p);
    I allowance=divide(mul(square(EXACT(width)),EXACT(sum)),8).u;
    Point *z[4];
    for(int mask=0;mask<(1<<r);mask++){
        for(int i=0;i<r;i++)z[i]=&p[i][(mask>>i)&1];
        corners[k]++;
        Interval f=vertex(z);
        if(f.l<allowance){
            if(f.u<0 || k>=20){
                printf("Refine bounds at depth %d: %lld %lld / 2^%d, allowance %lld, y =",k,f.l,f.u,BITS,allowance);
                for(int i=0;i<r;i++)printf(" %lld",z[i]->y);
                printf("\n");fflush(0);exit(2);
            }
            return 0;
        }
    }
    return 1;
}

static void search(I *x,I width,int k){
    if(k>deepest)deepest=k;
    total++;
    count[k]++;
    if(k>=3 && check_box(x,width,k)){
        leaves[k]++;
        done++;
        return;
    }
    ensure(k<20 && width>0 && !(width&1));
    I w=width/2;
    for(int mask=0;mask<(1<<r);mask++){
        I z[4];
        int sorted=1;
        for(int i=0;i<r;i++){
            z[i]=x[i]+(((mask>>i)&1)?w:0);
            if(i && z[i-1]>z[i])sorted=0;
        }
        if(sorted && z[0]+z[r-1]+w>=0)search(z,w,k+1);
    }
}

int main(int argc,char **argv){
    ensure(sizeof(I)==8 && sizeof(Wide)==16 && ((I)-3>>1)==-2 && ((Wide)-3>>1)==-2);
    int lo=0,hi=NUM-1,rl=2,rh=4;
    if(argc>1)lo=atoi(argv[1]);
    if(argc>2)hi=atoi(argv[2]);
    if(argc>3)rl=atoi(argv[3]);
    if(argc>4)rh=atoi(argv[4]);
    ensure(lo>=0 && hi<NUM && lo<=hi && rl>=2 && rh<=4 && rl<=rh);
    log2_bounds=log_unit(INT(2));
    for(int i=0;i<NUM;i++){
        I row[25];
        for(int j=0;j<25;j++){
            ensure(scanf("%lld",&row[j])==1);
            ensure(row[j]>=-6000000000LL && row[j]<=6000000000LL);
        }
        if(i<lo || i>hi)continue;
        Interval L=fraction(row[2],1000000000);
        ensure(L.l==L.u && L.l>0 && L.u<=6*ONE);
        for(int m=rl;m<=rh;m++){
            setrow(row,m);
            I x[4];
            for(int j=0;j<4;j++)x[j]=-L.l;
            for(int k=0;k<32;k++)count[k]=corners[k]=leaves[k]=0;
            total=done=deepest=0;
            search(x,2*L.l,0);
            I evaluated=0;
            for(int k=0;k<=deepest;k++)evaluated+=corners[k];
            printf("%d %d %lld %lld %lld %d\n",i,r,total,done,evaluated,deepest);
            fflush(0);
        }
    }
    return 0;
}

/* Finite-height filter. For each squarefree D<=10^12 detect a short
   period of sqrt(D) by either possible centre of the palindrome. Four
   blocks of denominator growth by 2^40 suffice for X>=2^320. */
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API __attribute__((visibility("default")))
#endif
typedef __UINT8_TYPE__ Byte;
typedef __UINT32_TYPE__ U;
typedef __UINT64_TYPE__ W;
typedef __uint128_t Big;
extern void *calloc(__SIZE_TYPE__,__SIZE_TYPE__);
extern void free(void *);
extern double sqrt(double);
#define NEED(x) do{ if(!(x)) return -__LINE__; }while(0)
static U root(W x){
    U a=(U)sqrt((double)x);
    while((W)(a+1)*(a+1)<=x)++a;
    while((W)a*a>x)--a;
    return a;
}
static W gcd0(W a,W b){while(b){W t=a%b;a=b;b=t;}return a;}

/* R[j+1]=a[j]Q[j]-R[j], Q[j+1]=Q[j-1]+a[j](R[j]-R[j+1]).
   For positive Q, updates modulo 2^32 agree with this identity, since
   the exact complete denominators are between 1 and 2 sqrt(D). */
static int center(W D,U s,U *count){
    U r=s,h=1,q=(U)(D-(W)s*s);
    if(q==1){*count=0;return 1;}
    W b=1,c=0;
    U blocks=0;
    for(U i=1;i<=400;i++){
        U a=(r+s)/q;
        U rr=a*q-r, qq=h+a*(r-rr);
        NEED(qq && qq<=2*s && rr<=s);
        *count=i;
        if(r==rr)return (int)(2*i);
        if(q==qq)return (int)(2*i+1);
        W t=b*a+c;
        c=b;b=t;
        if(t>=((W)1<<40)){
            if(++blocks==4)return 0;
            b=1;c=0;
        }
        r=rr;h=q;q=qq;
    }
    return -1000;
}

/* Recompute a selected short period from the original recurrence.
   Compare it with the centre prediction. The residue of Y is enough
   since gcd(X,D)=1, also when squaring a norm -1 unit. */
static int decide(W D,U s,U k,W *J,W *sum){
    W R=0,Q=1,y=0,yp=1;
    for(U i=0;i<k;i++){
        W a=(R+s)/Q,z=(a*y+yp)%D;
        yp=y;y=z;
        R=Q*a-R;
        NEED(R<=s);
        W val=D-R*R;
        NEED(val%Q==0);
        Q=val/Q;
        NEED(Q>0 && Q<=2*s && ((Q==1)==(i+1==k)));
    }
    if(k&1)y=2*y%D;
    *J=D/gcd0(D,y);
    *sum=y;
    NEED(*J%2);
    return 1;
}
API int check_period(W D,W *out){
    NEED(2<=D && D<=1000000000000ull);
    U s=root(D),steps;
    NEED((W)s*s!=D);
    int k=center(D,s,&steps);
    if(k<0)return k;
    out[0]=(W)k;out[1]=steps;
    out[2]=0;out[3]=0;
    return k?decide(D,s,(U)k,out+2,out+3):1;
}
API int period_range(W lo,W hi,W *out,W *rec,U cap){
    NEED(2<=lo && lo<=hi && hi<=1000000000000ull && hi-lo<4000000);
    Byte *skip=calloc(hi-lo+1,1);
    NEED(skip);
    for(W j=2;j*j<=hi;j++){
        W sq=j*j;
        for(W k=(lo+sq-1)/sq*sq;k<=hi;k+=sq) skip[k-lo]=1;
    }
    for(W D=lo;D<=hi;D++){
        if(skip[D-lo])continue;
        W z[4];
        int status=check_period(D,z);
        if(status!=1){free(skip);return status;}
        out[0]++;out[1]+=z[1];out[2]+=z[0]>0;out[3]+=z[0];
        out[4]+=D*(z[3]+z[0]+1)+z[2];
        if(z[0] && z[2]<=320){
            W n=out[5]++;
            if(n>=cap){free(skip);return -2000;}
            W *data=rec+3*n;
            data[0]=D;data[1]=z[0];data[2]=z[2];
        }
    }
    free(skip);
    return 1;
}


/* Run four independent continued fractions to hide division latency.
   The scalar routine above is kept for exact differential tests. */
typedef struct{
    W D,b,c;
    U s,r,h,q,count,j;
} State;
static inline int start_one(State *a,W D){
    U s=root(D);
    NEED((W)s*s<D);
    *a=(State){D,1,0,s,s,1,(U)(D-(W)s*s),0,0};
    return 1;
}
static inline int advance(State *a,U div){
    U r=a->r,q=a->q,i=++a->j;
    U rr=div*q-r,qq=a->h+div*(r-rr);
    NEED(qq && qq<=2*a->s && rr<=a->s && i<=400);
    if(i==1 && q==1){a->j=0;return 1;}
    if(r==rr)return (int)(2*i);
    if(q==qq)return (int)(2*i+1);
    W t=a->b*div+a->c;
    a->c=a->b;a->b=t;
    if(t>=((W)1<<40)){
        if(++a->count==4)return 0;
        a->b=1;a->c=0;
    }
    a->r=rr;a->h=q;a->q=qq;
    return 9999;
}
static inline int finalize(W D,U s,U steps,U k,W *out,W *rec,U cap){
    W J=0,y=0;
    if(k){
        int status=decide(D,s,k,&J,&y);
        if(status!=1)return status;
    }
    out[0]++;out[1]+=steps;out[2]+=k>0;out[3]+=k;
    out[4]+=D*(y+k+1)+J;
    if(k && J<=320){
        W n=out[5]++;
        if(n>=cap)return -2000;
        W *data=rec+3*n;
        data[0]=D;data[1]=k;data[2]=J;
    }
    return 1;
}
static int together(W lo,W hi,Byte *skip,W *out,W *rec,U cap){
    State a[4];
    W D=lo;
    for(U i=0;i<4;i++){
        while(D<=hi && skip[D-lo])D++;
        if(D>hi){
            for(U l=0;l<i;l++){
                W z[4];NEED(check_period(a[l].D,z)==1);
                NEED(finalize(a[l].D,a[l].s,(U)z[1],(U)z[0],out,rec,cap)==1);
            }
            return 1;
        }
        NEED(start_one(a+i,D++)==1);
    }
    for(;;){
        U div[4];
        for(U i=0;i<4;i++)div[i]=(a[i].r+a[i].s)/a[i].q;
        for(U i=0;i<4;i++){
            int k=advance(a+i,div[i]);
            if(k==9999)continue;
            if(k<0)return k;
            NEED(finalize(a[i].D,a[i].s,a[i].j,(U)k,out,rec,cap)==1);
            while(D<=hi && skip[D-lo])D++;
            if(D>hi){
                for(U l=0;l<4;l++){
                    if(l==i)continue;
                    /* Restart the at most three incomplete fractions
                       from the beginning. They have not been counted. */
                    W z[4];NEED(check_period(a[l].D,z)==1);
                    NEED(finalize(a[l].D,a[l].s,(U)z[1],(U)z[0],out,rec,cap)==1);
                }
                return 1;
            }
            NEED(start_one(a+i,D++)==1);
        }
    }
}

API int period_parallel(W lo,W hi,W *out,W *rec,U cap){
    NEED(2<=lo && lo<=hi && hi<=1000000000000ull && hi-lo<4000000);
    Byte *skip=calloc(hi-lo+1,1);
    NEED(skip);
    for(W j=2;j*j<=hi;j++){
        W sq=j*j;
        for(W k=(lo+sq-1)/sq*sq;k<=hi;k+=sq) skip[k-lo]=1;
    }
    int result=together(lo,hi,skip,out,rec,cap);
    free(skip);
    return result;
}


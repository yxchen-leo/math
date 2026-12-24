/* A second enumeration of the imaginary quadratic descent, by multiplying
   ideals and reducing their norm lattices. Only the generator of cases.
   No PARI or first enumeration code here. All bounds are exact integers. */
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API __attribute__((visibility("default")))
#endif
typedef __INT64_TYPE__ L;
typedef __INT32_TYPE__ I;
typedef __int128 Z;
typedef __UINT8_TYPE__ B;
#define CHECK(e) do {if(!(e))return -__LINE__;}while(0)
#define RUN(e) do {int rc=(e);if(rc<0)return rc;}while(0)
#define AMAX 1000000
#define BMAX 10000000
#define RANGE 2048
#define ROWS 2048
#define MAXJ 2500000
#define MAXT 8000000
typedef int (*consumer)(const L *, I);

static int ready;
static I sp[BMAX+1];
static B sf[BMAX+1];
static I head[RANGE];
typedef struct{I a,b,c,link;} Reduced;
static Reduced reduced[MAXJ];
typedef struct{L d,n,z;} Ideal;   /* d*(n, z+omega) */
typedef struct{L s,t;} Vec;       /* (s+t*sqrt(-A))/f */
typedef struct{I t,z;} Root;
static Root roots[MAXT];
static I first[AMAX+2];
static L items[ROWS*9], nrows;
static L data[10];
static consumer emit;
static I A,f,e,tau,K;
static L domS,domD;

static L gcd(L a,L b){
    while(b){ L h=a%b; a=b; b=h; }
    return a;
}
static L mod(Z a,L b){L r=(L)(a%b);return r<0?r+b:r;}
static L floorroot(L n){
    L low=0, high=1;
    while((Z)high*high<=n)high*=2;
    while(high>low+1){
        L m=(low+high)/2;
        if((Z)m*m<=n)low=m;else high=m;
    }
    return low;
}
static L egcd(L a,L b,L *u,L *v){
    if(!b){*u=1;*v=0;return a;}
    L x,y,h=egcd(b,a%b,&x,&y);
    *u=y; *v=x-(a/b)*y;
    return h;
}
static L power(L a,L n,L p){
    L v=1; a%=p;
    while(n){
        if(n&1)v=(v*a)%p;
        a=(a*a)%p;n>>=1;
    }
    return v;
}

/* Solve x^2=-A modulo the odd prime p, knowing p does not divide A.
   Return one of the two roots, or zero for a nonsquare. */
static L tonelli(L p){
    L a=p-A%p;
    if(power(a,(p-1)/2,p)!=1)return 0;
    if(p%4==3)return power(a,(p+1)/4,p);
    L m=p-1,s=0;
    while(!(m&1)){m>>=1;s++;}
    L z=2;
    while(power(z,(p-1)/2,p)!=p-1)++z;
    L c=power(z,m,p),t=power(a,m,p),x=power(a,(m+1)/2,p);
    while(t!=1){
        L i=1,tmp=t*t%p;
        while(tmp!=1 && i<s){++i;tmp=tmp*tmp%p;}
        if(i>=s)return -1;
        L b=power(c,1LL<<(s-i-1),p);
        x=x*b%p; c=b*b%p; t=t*c%p; s=i;
    }
    return x;
}

/* Initialize the roots modulo t for the ideals (t,z+omega) of norm t.
   Only squarefree t coprime to A are needed, 2 only if A=7 mod 8. */
static int split_roots(I end){
    I n=1;first[1]=0;roots[0]=(Root){1,0};
    for(I t=2;t<=end;t++){
        first[t]=n;
        if(!sf[t] || (t%2==0 && A%8!=7))continue;
        I p=sp[t],m=t/p;
        if(m==1){
            if(A%p==0)continue;
            L z=0;
            if(p>2){
                L u=tonelli(p);
                CHECK(u>=0);
                if(!u)continue;
                CHECK((u*u+A)%p==0);
                /* f*z+e=u mod p */
                z=mod(u-e,p);
                if(f==2)z=(z+((z&1)?p:0))/2;
            }
            L w=mod(-z-tau,p);
            CHECK((z*z+tau*z+K)%p==0 && (w*w+tau*w+K)%p==0 && z!=w);
            CHECK(n+2<=MAXT);
            roots[n++]=(Root){t,(I)z};
            roots[n++]=(Root){t,(I)w};
        }else{
            if(first[p+1]==first[p] || first[m+1]==first[m])continue;
            L u,v;
            CHECK(egcd(m,p,&u,&v)==1);
            for(I j=first[m];j<first[m+1];j++)for(I k=first[p];k<first[p+1];k++){
                L x=roots[j].z;
                L y=x+m*mod((roots[k].z-x)*u,p);
                CHECK(y>=0 && y<t && (y*y+tau*y+K)%t==0 && n<MAXT);
                roots[n++]=(Root){t,(I)y};
            }
        }
    }
    first[end+1]=n;
    return 0;
}

/* omega=(e+sqrt(-A))/f, omega^2=tau*omega-K.
   Compute a product using the gcd of the omega coordinates of its four
   generators. Homogeneous contents d are factored back after multiplication. */
static int product(Ideal a, Ideal b,Ideal *out){
    L U=a.n,V=b.n,x=a.z,y=b.z;
    L r,s,t,w,uv=U*V;
    CHECK(0<U && 0<V && (Z)U*V<=2000000000000LL);
    L h=egcd(U,V,&r,&s);
    L g=egcd(h,x+y+tau,&t,&w);
    CHECK(g>0 && uv%(g*g)==0);
    L comb=mod((Z)r*U*y+(Z)s*V*x,uv);
    L scalar=mod((Z)comb*t+(Z)w*((Z)x*y-K),uv);
    CHECK(scalar%g==0);
    L n=uv/g/g,z=scalar/g%n;
    CHECK(((Z)z*z+tau*z+K)%n==0);
    *out=(Ideal){a.d*b.d*g,n,z};
    return 0;
}
static inline Z dot(Vec a,Vec b){return (Z)a.s*b.s+(Z)A*a.t*b.t;}
static inline Z norm(Vec a){return dot(a,a);}
static int gauss(Ideal u, Vec *r1, Vec *r2){
    Vec x={f*u.n,0},y={f*u.z+e,1};
    for(I j=0;j<128;j++){
        Z a=norm(x),b=norm(y);
        if(b<a){Vec tmp=x;x=y;y=tmp; a=b;}
        Z c=dot(x,y);
        CHECK(a>0);
        if(-a<=2*c && 2*c<=a){
            CHECK(norm(y)>=a && a%((Z)f*f*u.n)==0 && norm(y)%((Z)f*f*u.n)==0);
            Z det=(Z)x.s*y.t-(Z)y.s*x.t;
            CHECK(det==f*u.n || det==-f*u.n);
            *r1=x;*r2=y;return 0;
        }
        Z div=(c+(c<0?-(a/2):a/2))/a;
        Z s=y.s-div*x.s,t=y.t-div*x.t;
        CHECK(-(1LL<<44)<s && s<(1LL<<44) && -(1LL<<44)<t && t<(1LL<<44));
        y=(Vec){(L)s,(L)t};
    }
    return -__LINE__;
}

static int flush_rows(void){
    if(nrows){
        CHECK(emit(items,(I)nrows)==0);
        nrows=0;
    }
    return 0;
}
static int lattice(Reduced j,Ideal u,L t,I d,L bmax){
    Vec x,y;
    RUN(gauss(u,&x,&y));
    L den=f*f*u.n;
    L a=(L)(norm(x)/den), c=(L)(norm(y)/den);
    CHECK(a>0 && c>=a && (Z)u.n*u.d*u.d==(Z)j.a*j.a*j.a*t*t);
    data[3]++;
    /* norm(i*x+j*y) >= (norm(x)*i^2 + norm(y)*j^2)/2 */
    L limit=d*bmax;
    if(a>2*limit)return 0;
    L ix=floorroot(2*limit/a),iy=floorroot(2*limit/c);
    for(L k=0;k<=iy;k++)for(L h=k?-ix:1;h<=ix;h++){
        Vec z={h*x.s+k*y.s,h*x.t+k*y.t};
        Z nz=norm(z);
        if(nz>(Z)limit*den)continue;
        CHECK(nz>0 && nz%den==0);
        data[4]++;
        L q=(L)(nz/den);
        CHECK(q%d==0 || d==2);
        if(q%d)continue;
        L b=q/d;
        CHECK(b>0 && b<=bmax && b<=BMAX);
        if(!sf[b] || (!(b%2) && d==1) || gcd(b,t)!=1 || gcd(b,A)!=1)continue;
        if(z.s<0 || (!z.s && z.t<0)){z.s=-z.s;z.t=-z.t;}
        if(z.t<0)continue; /* conjugate plus reflection is also covered */
        L s=z.s*u.d, w=z.t*u.d;
        CHECK((s-w)%f==0 && (Z)s*s+(Z)A*w*w==(Z)d*b*t*t*f*f*j.a*j.a*j.a);
        L *p=items+9*nrows++;
        p[0]=A;p[1]=j.a;p[2]=j.b;p[3]=j.c;p[4]=d;p[5]=b;p[6]=t;p[7]=s;p[8]=w;
        data[5]++;
        if(nrows==ROWS)RUN(flush_rows());
    }
    return 0;
}

static int for_kernel(I pos){
    f=A%4==3?2:1;
    e=f-1;tau=2*e/f;K=(e*e+A)/(f*f);
    L topS=domS/A, topD=floorroot(domD/((L)A*A*A));
    L maxT=floorroot(topD);
    if(topS>maxT)maxT=topS;
    CHECK(0<maxT && maxT<=AMAX);
    RUN(split_roots((I)maxT));
    CHECK(pos>=0);
    data[0]++;
    data[1]+=first[maxT+1];
    /* Each root determines t and a choice of split branches. */
    for(I k=0;k<first[maxT+1];k++){
        L t=roots[k].t,z=roots[k].z;
        L bmax=topS/t;
        if(topD/(t*t)>bmax)bmax=topD/(t*t);
        CHECK(bmax>0 && bmax<=BMAX && sf[t] && gcd(A,t)==1);
        /* For large A the loop has almost always just t=1. */
        Ideal v={1,t,z},v2;
        if(t!=1)RUN(product(v,v,&v2));
        for(I l=pos;l>=0;l=reduced[l].link){
            Reduced j=reduced[l];
            L a=j.a,b=j.b;
            CHECK((b+e)%f==0 && b*b+A==a*f*f*j.c && j.c>=a);
            L rho=mod(-(b+e)/f,a);  /* conjugate ideal */
            CHECK((rho*rho+tau*rho+K)%a==0);
            Ideal J={1,a,rho},j2,j3,u;
            if(a==1) j3=J;
            else {RUN(product(J,J,&j2)); RUN(product(j2,J,&j3));}
            if(t!=1) RUN(product(j3,v2,&u)); else u=j3;
            data[2]++;
            if(t%2)RUN(lattice(j,u,t,1,bmax));
            if(A%8==7)RUN(lattice(j,u,t,2,bmax));
        }
    }
    return 0;
}

/* Generate all reduced ideals in a short interval of squarefree A using
   A = f^2 a c - b^2. Include both boundaries and both signs of b. */
static int part(I start,I stop){
    for(I i=0;i<=stop-start;i++)head[i]=-1;
    I total=0;
    for(I g=1;g<=2;g++)
    for(I a=1;3*g*g*a*a<=4*stop;a++){
        I val=a*g*g, m=g*a/2;
        for(I b=-m;b<=m;b++){
            if(g==2 && b%2==0)continue;
            I c=(start+b*b+val-1)/val;
            if(c<a)c=a;
            for(I j=val*c-b*b;j<=stop;j+=val,++c){
                if(!sf[j] || (j%4==3)!=(g==2))continue;
                CHECK(j>=start && total<MAXJ);
                reduced[total]=(Reduced){a,b,c,head[j-start]};
                head[j-start]=total++;
            }
        }
    }
    for(A=start;A<=stop;A++){
        if(!sf[A])continue;
        RUN(for_kernel(head[A-start]));
    }
    return 0;
}
API int ideal_range(L S,L D,I from,I to, consumer callback,L *counters){
    CHECK(S>=0 && S<=AMAX && D>=0 && D<=100000000000000LL);
    CHECK(0<from && from<=to && to<=AMAX && (to<=S || (L)to*to*to<=D));
    if(!ready){
        sf[1]=1;
        for(I p=2;p<=BMAX;p++){
            if(!sp[p])for(I i=p;i<=BMAX;i+=p)if(!sp[i])sp[i]=p;
            sf[p]=sf[p/sp[p]] && (p/sp[p])%sp[p]!=0;
        }
        ready=1;
    }
    domS=S;domD=D; emit=callback;nrows=0;
    for(I i=0;i<10;i++)data[i]=0;
    for(I start=from;start<=to;start+=RANGE){
        I stop=start+RANGE-1;
        if(stop>to)stop=to;
        RUN(part(start,stop));
    }
    RUN(flush_rows());
    for(I i=0;i<10;i++)counters[i]=data[i];
    return 1;
}


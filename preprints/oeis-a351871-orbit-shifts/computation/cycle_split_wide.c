/* Replay every WIDE row from the period-14 computation. Not input
   to the fast prefix search. For the final variable Y, store each
   numerator P*Y+Q with P<2^66, Q<2^119; H<2^55. All Y tested
   in check_y are below 2^55 and all larger candidates go to Python.
   The search never silently drops an unsupported case. */
#define main small_integer_main
#include "cycle_split.c"
#undef main
extern int getchar(void);

static I count,branches,examined,integrals,pending,skipped,actual,walk,maxwalk;
static W inputs[CAP];
static W constants[CAP];
static I denom, pivot, pivotf, lastvar, lowlast;
static int integer(void){
    int c=getchar();while(c>=0 && c<=32)c=getchar();return c;
}
static I readnum(void){
    int c=integer();require('0'<=c && c<='9');
    I x=0;
    do{require(x<((I)1<<58));x=x*10+(c-'0');c=getchar();}
    while('0'<=c && c<='9');
    require(c<=32);
    return x;
}
static void further(I kind){
    pending++;
    printf("REST %lld %lld %lld %lld\n",count,kind,pivot,pivotf);
    fflush(0);
}
static void check_y(I w){
    ++examined;
    W x[CAP];
    for(int i=0;i<n;i++){
        W v=(W)inputs[i]*w+constants[i],u=divide(v,denom);
        I need=d[i]?d[i]:lowlast;
        if(u*denom!=v || u<low || u<2*need+1 || !(u&1))return;
        x[i]=u;
        if(x[i]>x[0])return;
    }
    ++integrals;
    if(x[0]<threshold)return;
    for(int i=0;i<n;i++){
        W a=x[prev[i]],b=x[pp[i]],g=widegcd(a,b);
        if(x[i]!=g+(a+b)/g)return;
    }
    ++actual;
    printf("FOUND %lld pivot=%lld f=%lld Y=%lld\n",count,pivot,pivotf,w);
    fflush(0);exit(1);
}
/* Merge p*Y+q=0 mod N into Y=R mod M. Products of moduli past
   119 bits can safely be omitted, with no pruning in that case. */
static inline int combine119(W *R,W *M,I p,I q,I N){
    require(N>0 && N<((I)1<<61));
    I a=mulmod((I)(*M%N),p,N),b=(mulmod((I)(*R%N),p,N)+q)%N;
    I g=gcd(a,N);
    if(b%g)return 0;
    I J=N/g;
    if(J==1||*M>=(((W)1<<119)/J))return 1;
    I x=mulmod(invmod(a/g,J),(J-b/g)%J,J);
    *R+=(*M)*x;*M*=J;
    return 1;
}
static void lastwide(void){
    ++branches;
    int j=prev[lastvar],l=pp[lastvar];
    W A=inputs[j]+inputs[l];
    I H=denom;
    W B=constants[j]+constants[l];
    W startG=divide(A,H)+1;
    if(startG>=LIMIT){further(1);return;}
    I G=max((I)startG,lowlast);
    W R=1,M=2;
    I lower=max(max(low,2*G+1),(I)divide(4*A+H-1,H));
    for(int i=0;i<n;i++){
        I target=max(i?low:max(low,threshold),2*(d[i]?d[i]:lowlast)+1);
        W need=(W)H*target-constants[i];
        if(need>0){
            if(!inputs[i])return;
            W more=divide(need+inputs[i]-1,inputs[i]);
            if(more>=LIMIT){further(1);return;}
            if(more>lower)lower=(I)more;
        }
        if(d[i]>1 && (d[i]&1) && (W)d[i]*H<((I)1<<61)){
            int t=prev[i];
            I N=d[i]*H;
            if(!combine119(&R,&M,inputs[t]%N,(I)(constants[t]%N),N))return;
        }
        if(2*H<((I)1<<61)){
            I N=2*H;
            if(!combine119(&R,&M,inputs[i]%N,(I)((constants[i]+H)%N),N))return;
        }
    }
    W y=R;
    if(y<lower)y+=((lower-y+M-1)/M)*M;
    if(y>lower)lower=y>=LIMIT?max(lower,LIMIT):(I)y;
    /* Even assigned d is the reduced sum. The ratio between the
       second predecessor and its true gcd must be an odd integer
       less than d. It lies between its value at lower and its limit. */
    for(int i=0;i<n;i++)if(d[i] && !(d[i]&1)){
        int a=prev[i];
        W p=inputs[a],s=inputs[i];
        W b=constants[a],e=constants[i]-(W)H*d[i];
        W start=(W)p*lower+b,base=(W)s*lower+e;
        if(!s || base<=0)continue;
        W l1=divide(start+base-1,base),l2=divide(p+s-1,s);
        W h1=divide(start,base),h2=divide(p,s);
        W lb=l1<l2?l1:l2,ub=h1>h2?h1:h2;
        if(!(lb&1))lb++;
        if(lb>ub || lb>=d[i])return;
    }
    I cnt=0;
    for(;;G++){
        if(++cnt>400000 || G>=LIMIT){further(1);return;}
        ++walk;if(cnt>maxwalk)maxwalk=cnt;
        W P=(W)H*G-A,T=(W)A*G+B;
        W q=divide(T,P),top=q+G;
        if(q<=G || top<y)return;
        if(top<LIMIT && (top-y)/M<8+cnt/3){
            for(;y<=top;y+=M){
                W t=(W)A*y+B,s=divide(t,H);
                if(s*H==t && !(s&1) && square_pos((W)y*y-4*s,y))check_y((I)y);
            }
            return;
        }
        if(q*P==T && top%M==R){
            if(top>=LIMIT){further(1);return;}
            check_y((I)top);
        }
    }
}
/* An assigned odd d imposes x_(s-1)=0 modulo d. Combine it
   with the pivot equation by elimination. The last quadratic
   discriminant times the square of the (possibly singular)
   common denominator must be a square modulo d. */
#define QC 131072
static unsigned char goodDisc[CAP][QC],isSquare[QC];
static I periodDisc[CAP];
static int prepareDisc(Table *t,int j,I width){
    int nw=0;
    if(width<10000)return 0;
    int i=t->idx[j],l=t->idx[1-j];
    for(int s=0;s<n;s++)if((d[s]&1) && d[s]>=63 && d[s]<QC && d[s]*12<width){
        I m=d[s],k=t->K%m;
        I a=(t->A[prev[i]][j]+t->A[pp[i]][j])%m;
        I b=(t->A[prev[i]][1-j]+t->A[pp[i]][1-j])%m;
        I c=(t->B[prev[i]]+t->B[pp[i]])%m;
        I r=(t->A[prev[l]][j]+t->A[pp[l]][j])%m;
        I q=(t->A[prev[l]][1-j]+t->A[pp[l]][1-j])%m;
        I z=(t->B[prev[l]]+t->B[pp[l]])%m;
        int u=prev[s];
        I A=t->A[u][j]%m,B=t->A[u][1-j]%m,C=t->B[u]%m;
        if(!k || (!A && !B))continue;
        for(I f=0;f<m;f++)isSquare[f]=0;
        for(I f=0;f<m;f++)isSquare[f*f%m]=1;
        int allowed=0;
        for(I f=0;f<m;f++){
            I H=(k*f+m-a)%m,F=(c+k*f*f)%m;
            I T=(H*B+b*A)%m,X=(B*F+m*m-b*C)%m;
            I Y=(2*m*m-A*F-H*C)%m;
            I J=(r*X+q*Y+z*T)%m,L=k*Y%m;
            I R=(L*L+4*m*m-4*(k*T%m)*J)%m;
            goodDisc[nw][f]=isSquare[R];allowed+=isSquare[R];
        }
        if(allowed*10<=9*m)periodDisc[nw++]=m;
    }
    return nw;
}
static inline int disc_pass(I f,int ndisc){
    for(int i=0;i<ndisc;i++)if(!goodDisc[i][f%periodDisc[i]])return 0;
    return 1;
}
static int solve2(Table *t){
    int any=0;
    I m=low;
    for(int j=0;j<2;j++){
        int z=t->idx[j];I s=t->A[prev[z]][j]+t->A[pp[z]][j];
        m=max(m,max((4*s+t->K-1)/t->K,2*t->lo[z]+1));
    }
    if(m>=LIMIT)return 0;
    for(int u=0;u<2;u++){
        int i=t->idx[u],j=t->idx[1-u],h=prev[i],l=pp[i];
        I k=t->K,a=t->A[h][u]+t->A[l][u],b=t->A[h][1-u]+t->A[l][1-u],c=t->B[h]+t->B[l];
        I lo=max(t->lo[i],a/k+1), hi=bound(k,a+b,c,m);
        if(hi<0)return 0;
        if(lo>hi)continue;
        Wheel wheel[17];int nw=wheel2(t,u,hi-lo+1,wheel);
        if(nw<0)continue;
        Fast v={0};prepare2(t,u,hi,&v);
        if(hi>=((I)1<<34))return 0;
        pivot=i;lastvar=j;lowlast=t->lo[j];
        int ndisc=prepareDisc(t,u,hi-lo+1);
        for(I f=lo;f<=hi;f++){
            if(!disc_pass(f,ndisc))continue;
            if(!wheel_pass(wheel,nw,f))continue;
            if(v.on && !possible2(&v,f))continue;
            d[i]=f;int ok=backward_pass(i);d[i]=0;if(!ok)continue;
            if((W)k*f-a>=LIMIT)return 0;
            denom=k*f-a;
            for(int z=0;z<n;z++){
                W p=(W)t->A[z][u]*b+(W)t->A[z][1-u]*denom;
                W q=(W)t->A[z][u]*c+(W)t->B[z]*denom;
                require(p%k==0 && q%k==0);
                p=divide(p,k);q=divide(q,k)+(W)t->A[z][u]*f*f;
                if(p>=((W)1<<66) || q>=((W)1<<119))return 0;
                inputs[z]=p;constants[z]=q;
            }
            d[i]=f;pivotf=f;lastwide();d[i]=0;
            any=1;
        }
    }
    (void)any;
    return 1;
}
int main(void){
    I total=readnum();
    for(count=1;count<=total;count++){
        n=(int)readnum();threshold=readnum();low=readnum();
        require(3<=n && n<=CAP && threshold>=11 && low>=1);
        (void)readnum();int r=(int)readnum();
        Table *t=&levels[2];t->K=readnum();require(t->K>0 && t->K<LIMIT);
        require(1<=r && r<=2);
        for(int j=0;j<r;j++){t->idx[j]=(int)readnum();require(t->idx[j]>=0 && t->idx[j]<n);}
        for(int i=0;i<n;i++){
            d[i]=readnum();prev[i]=(i+n-1)%n;pp[i]=(i+n-2)%n;
        }
        for(int j=0;j<r;j++)d[t->idx[j]]=0;
        for(int i=0;i<n;i++)t->lo[i]=readnum();
        for(int i=0;i<n;i++){
            for(int j=0;j<r;j++)t->A[i][j]=readnum();
            t->B[i]=readnum();
        }
        if(r==2){
            if(!solve2(t)){pivot=-1;pivotf=0;further(0);skipped++;}
        }else{
            denom=t->K;pivot=-1;pivotf=0;
            lastvar=t->idx[0];lowlast=t->lo[lastvar];
            for(int j=0;j<n;j++){inputs[j]=t->A[j][0];constants[j]=t->B[j];}
            lastwide();
        }
        if(count%100==0){printf("AT %lld of %lld\n",count,total);fflush(0);}
    }
    require(integer()<0);
    printf("CHECKED %lld branches=%lld walk=%lld maxwalk=%lld examined=%lld integral=%lld pending=%lld missed=%lld actual=%lld\n",
        total,branches,walk,maxwalk,examined,integrals,pending,skipped,actual);
    return 0;
}

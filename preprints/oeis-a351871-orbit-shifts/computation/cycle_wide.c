/* Revisit r=1,2 WIDE nodes of cycle_fast.c. The last row intercepts
   are allowed to occupy 119 bits. Unsupported isolated cases are
   printed as number-of-record plus pivot data for Python replay. */
#define main small_integer_main
#include "cycle_fast.c"
#undef main
extern int getchar(void);

static I count,branches,examined,integrals,pending,skipped,actual,walk,maxwalk;
static I inputs[CAP];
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
static void lastwide(void){
    ++branches;
    int j=prev[lastvar],l=pp[lastvar];
    I A=inputs[j]+inputs[l],H=denom;
    W B=constants[j]+constants[l];
    I G=max(A/H+1,lowlast),R=1,M=2;
    if(G>=((I)1<<59)){further(1);return;}
    I lower=max(max(low,2*G+1),(4*A+H-1)/H);
    /* Even assigned d is the reduced sum. The ratio between the
       second predecessor and its true gcd must be an odd integer
       less than d. It lies between its value at lower and its limit. */
    for(int i=0;i<n;i++)if(d[i] && !(d[i]&1)){
        int a=prev[i];
        I p=inputs[a],s=inputs[i];
        W b=constants[a],e=constants[i]-(W)H*d[i];
        W start=(W)p*lower+b,base=(W)s*lower+e;
        if(!s || base<=0)continue;
        W l1=divide(start+base-1,base),l2=divide((W)p+s-1,s);
        W h1=divide(start,base),h2=divide(p,s);
        W lb=l1<l2?l1:l2,ub=h1>h2?h1:h2;
        if(!(lb&1))lb++;
        if(lb>ub || lb>=d[i])return;
    }
    for(int i=0;i<n;i++){
        I target=max(i?low:max(low,threshold),2*(d[i]?d[i]:lowlast)+1);
        W need=(W)H*target-constants[i];
        if(need>0){
            if(!inputs[i])return;
            W more=divide(need+inputs[i]-1,inputs[i]);
            if(more>=LIMIT){further(1);return;}
            if(more>lower)lower=(I)more;
        }
        if(d[i]>1 && (d[i]&1) && (W)d[i]*H<LIMIT){
            int t=prev[i];
            I N=d[i]*H;
            if(!combine(&R,&M,inputs[t]%N,(I)(constants[t]%N),N))return;
        }
        if(2*H<LIMIT){
            I N=2*H;
            if(!combine(&R,&M,inputs[i]%N,(I)((constants[i]+H)%N),N))return;
        }
    }
    I y=R;
    if(y<lower)y+=((lower-y+M-1)/M)*M;
    I cnt=0;
    for(;;G++){
        if(++cnt>10000000 || G>=((I)1<<59)){further(1);return;}
        ++walk;if(cnt>maxwalk)maxwalk=cnt;
        W P=(W)H*G-A,T=(W)A*G+B;
        W q=divide(T,P),top=q+G;
        if(q<=G || top<y)return;
        if(top<LIMIT && (top-y)/M<8+cnt/3){
            for(;y<=top;y+=M){
                W t=(W)A*y+B,s=divide(t,H);
                if(s*H==t && !(s&1) && square_pos((W)y*y-4*s,y))check_y(y);
            }
            return;
        }
        if(q*P==T && top%M==R){
            if(top>=LIMIT){further(1);return;}
            check_y((I)top);
        }
    }
}
static int solve2(Table *t){
    int any=0;
    for(int u=0;u<2;u++){
        int i=t->idx[u],j=t->idx[1-u],h=prev[i],l=pp[i];
        I k=t->K,a=t->A[h][u]+t->A[l][u],b=t->A[h][1-u]+t->A[l][1-u],c=t->B[h]+t->B[l];
        I lo=max(t->lo[i],a/k+1), hi=bound(k,a+b,c,low);
        if(hi<0)return 0;
        if(lo>hi)continue;
        Wheel wheel[17];int nw=wheel2(t,u,hi-lo+1,wheel);
        if(nw<0)continue;
        Fast v={0};prepare2(t,u,hi,&v);
        if(hi>=((I)1<<30))return 0;
        pivot=i;lastvar=j;lowlast=t->lo[j];
        for(I f=lo;f<=hi;f++){
            if(!wheel_pass(wheel,nw,f))continue;
            if(v.on && !possible2(&v,f))continue;
            if((W)k*f-a>=LIMIT || (W)k*f*f+c>=((W)1<<65))return 0;
            denom=k*f-a;W N=(W)k*f*f+c;
            for(int z=0;z<n;z++){
                W p=(W)t->A[z][u]*b+(W)t->A[z][1-u]*denom;
                W q=(W)t->A[z][u]*N+(W)t->B[z]*denom;
                require(p%k==0 && q%k==0);
                p=divide(p,k);q=divide(q,k);
                if(p>=LIMIT || q>=((W)1<<119))return 0;
                inputs[z]=(I)p;constants[z]=q;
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

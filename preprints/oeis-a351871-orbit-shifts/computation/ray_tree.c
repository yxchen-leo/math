/* OEIS A351871. Search lifts of every length from an initially
   proportional pair. Range applies to primitive starting coefficients
   a,b ONLY. Any pair exceeding the fast arithmetic or depth budget
   is printed once for exact replay with ray_tree.py.
   Build with a GCC/Clang compiler supporting __int128. */
extern int printf(const char*,...);
extern int fflush(void*);
extern int atoi(const char*);
typedef long long I;
typedef __int128 W;
#define LIM ((I)1<<55)
#define MAX_G 1000000000LL
#define CAP 512
typedef struct { I x,y,r,s,e; } Arc;
static Arc arcs[CAP];
static I a,b,nodes,roots,aligns,top,deep,wide,cand,peakM;
static int redo;
static I gcd(I x,I y){while(y){I t=x%y;x=y;y=t;}return x;}
static I mulmod(I x,I y,I n){
    if(!y || x<((I)1<<62)/y)return x*y%n;
    return (I)(((W)x*y)%n);
}
static I inv(I x,I q){
    I a0=1,a1=0,u=x,v=q;
    while(v){I k=u/v,r=u%v,t=a0-a1*k;u=v;v=r;a0=a1;a1=t;}
    if(u!=1){redo=1;return 0;}
    return a0<0?a0+q:a0;
}
static int allowed(I x,I y,I r,I s,I e,I V,I M){
    /* e divides M. At all t = V mod M, gcd(X,Y,M) is fixed. */
    I X=mulmod(x,V,M)+r%M;
    I d=gcd(X,M);
    return d==e || gcd(d,mulmod(y,V,d)+s%d)==e;
}
static void visit(I x,I y,I r,I s,I V,I M,int k,int h);
static void step(I x,I y,I r,I s,I V,I M,int k,int h,I e){
    I z=(x+y)/e,t=e+(r+s)/e;
    if(!((z+t)&1))return;
    I d=gcd(M,e),J=e/d;
    I A=(mulmod(x,V,e)+r%e)%e;
    if(A%d)return;
    I U=V,L=M;
    if(J>1){
        W big=(W)M*J;
        if(big>=LIM){redo=1;return;}
        L=(I)big;
        I u=inv(mulmod(x,M/d,J),J);
        U+=M*mulmod((J-A/d)%J,u,J);
    }
    if(!allowed(x,y,r,s,e,U,L))return;
    if(J>1)for(int i=0;i<h;i++){
        Arc v=arcs[i];
        if(!allowed(v.x,v.y,v.r,v.s,v.e,U,L))return;
    }
    arcs[h]=(Arc){x,y,r,s,e};
    visit(y,z,s,t,U,L,k+1,h+1);
}
static void visit(I x,I y,I r,I s,I V,I M,int k,int h){
    if(redo || x==y)return;
    if(x>=LIM || y>=LIM || r>=LIM || s>=LIM || k>=CAP){redo=1;return;}
    nodes++;
    if(k>deep)deep=k;
    if(x>top)top=x;
    if(y>top)top=y;
    if(M>peakM)peakM=M;
    if((W)x*s==(W)y*r){
        ++aligns;
        if(x==a && y==b){
            ++cand;
            printf("CANDIDATE %lld %lld %lld %d %lld %lld\n",a,b,r/x,k,V,M);
            fflush(0);
            return;
        }
        visit(y,1,s,r/x+x+y,V,M,k+1,h);
        return;
    }
    I g=gcd(x+y,r+s);
    if(g>MAX_G){redo=1;return;}
    for(I j=1;j*j<=g;j++)if(!(g%j)){
        if(!((j+x+y)&1))step(x,y,r,s,V,M,k,h,j);
        if(j*j!=g && !((g/j+x+y)&1))step(x,y,r,s,V,M,k,h,g/j);
    }
}
int main(int argc,char**argv){
    if(argc<2)return 2;
    int N=atoi(argv[1]),low=argc>2?atoi(argv[2]):1;
    if(N>1000000 || low<1 || low>N)return 2;
    for(a=3;a<=N;a+=2)for(b=3;b<=N;b+=2){
        if((a<low && b<low) || gcd(a,b)!=1)continue;
        roots++;redo=0;
        visit(b,1,0,a+b,0,2,1,0);
        if(redo){wide++;printf("WIDE %lld %lld\n",a,b);fflush(0);}
    }
    printf("END range=[%d,%d] roots=%lld nodes=%lld maximum=%lld depth=%lld alignments=%lld peakM=%lld wide=%lld candidates=%lld\n",low,N,roots,nodes,top,deep,aligns,peakM,wide,cand);
    return cand?1:0;
}

/* Candidate finder for congruence sieves about i=-R.
   Plain C with no library dependency other than the C runtime.
   All output is rechecked by a separate verifier.
   Each nonzero parameter t equals i+R, not i. */
typedef unsigned int u32;
typedef unsigned short u16;
typedef unsigned char u8;
typedef long long i64;
extern int printf(const char *,...);
extern int fflush(void *);
extern int atoi(const char *);
#define MAXH 256
#define M 1600
#define W (2*M+1)
#define F (2*MAXH+1)
#define MAXBANS 16384
static int divs[M][64],dc[M],largest[M],powq[M],nb[M],nban,prime[M],np;
static int forbP[MAXBANS],forbV[MAXBANS],turn,GCD0[F][M],GG[F][M];
static int R,U,phase,J,starts,work;
static int stamp[F][W][2],live[F][W][2],lowtwo[F];
static int banned[M][F],bancount[M];
static unsigned int clockid;
static int qstep[M];
static inline int mag(int x){return x<0?-x:x;}
static inline int gcd(int a,int b){while(b){int z=a%b;a=b;b=z;}return a;}
static inline int low(int x){return x ? x&(-x):16384;}
static inline int mod(int x,int m){int z=x%m;return z<0?z+m:z;}
static void setup(int u) {
    U=u;
    for(int p=1;p<M;p+=2)
        for(int n=p;n<M;n+=p)divs[n][dc[n]++]=p;
    for(int p=3;p<M;p+=2)if(dc[p]==2){
        prime[np++]=p;
        for(int n=p;n<M;n+=p)largest[n]=p;
        int k=1;
        while(u%p==0){k*=p;u/=p;}u=U;
        powq[p]=k*p;
        qstep[p]=powq[p]>F?F:powq[p];
    }
}
/* state coordinates satisfy -6(max(-t,0)+7) < y < max(0, 6t) */
static inline int in(int t,int y){return (t<0 ? y>-6*(7-t) : y>-42) && (t>0 ? y<6*t:y<0);}
static int gcdU(int t,int y){
    int *z=&GCD0[t+MAXH][mag(y)];
    if(!*z)*z=gcd(gcd(mag(y),U),mag(R-t));
    return *z;
}
struct Move { int y[16],p[16],n; };
static inline void push(struct Move *v,int t,int y,int p){
    if(in(t+1,y)){int j=v->n++;v->y[j]=y;v->p[j]=p;}
}
static inline void children(struct Move *v,int t,int y,int p,int d){
    int a=lowtwo[t+MAXH];
    v->n=0;
    if(p||a==1){
        if(d==1)push(v,t,y+t,(p+t+1)&1);
        else push(v,t,y/d,p);
    }else{
        int z=y/d;
        for(int u=2;u<=a && !(z&1);u*=2) {
            z/=2;push(v,t,z,1);
            if(u==a)push(v,t,z,0);
        }
    }
}
/* Is there a surviving continuation using only the factors imposed by U? */
static int survives(int t,int y,int p){
    if(!y||t>=J)return 1;
    int x=t+MAXH,i=y+M;
    if(stamp[x][i][p]==turn)return live[x][i][p];
    stamp[x][i][p]=turn;
    struct Move v;
    children(&v,t,y,p,gcdU(t,y));
    int l=0;
    for(int j=0;j<v.n;j++)if(survives(t+1,v.y[j],v.p[j])){l=1;break;}
    live[x][i][p]=l;
    return l;
}
static inline int blocked(int t,int l) {
    while(l>1){
        int p=largest[l];
        if(banned[p][(t+MAXH)%qstep[p]]==turn)return 1;
        do{l/=p;}while(l%p==0);
    }
    return 0;
}
struct Set{int y[2*W],p[2*W],n;};
static struct Set S[2];
static u32 seen[W][2];
static inline void put(struct Set *a,int y,int p) {
    if(seen[y+M][p]==clockid)return;
    seen[y+M][p]=clockid;
    int k=a->n++;
    a->y[k]=y;a->p[k]=p;
}
static inline void fresh(struct Set *a){
    a->n=0;
    if(++clockid==0){
        for(int k=0;k<W;k++)seen[k][0]=seen[k][1]=0;
        clockid=1;
    }
}
static void begin(int r,int width) {
    R=r;
    for(int t=MAXH-width;t<=MAXH+width;t++)for(int i=0;i<=6*(width+7);i++)GCD0[t][i]=0;
}
static double search(int r,int a,int H,int end,double cut) {
    if(++turn<=0)return -2;
    phase=a;J=end;
    for(int t=-H;t<J;t++)lowtwo[t+MAXH]=low(t-a);
    fresh(&S[0]);
    for(int y=-1;y>-6*(H+7);--y)for(int p=0;p<2;p++){
        if(survives(-H,y,p))return -1;
        put(&S[0],y,p);
    }
    nban=0;work=0;
    double prob=1;
    for(int t=-H;t<end;t++){
        struct Set *cur=S+((H+t)&1),*next=S+((H+t+1)&1);
        if(cur->n==0)return prob;
        work+=cur->n;
        fresh(next);
        for(int i=0;i<cur->n;i++){
            int y=cur->y[i],p=cur->p[i];
            if(y==0)return -2;
            int m=gcdU(t,y),k=mag(y)/m;
            for(int j=0;j<dc[k];j++){
                int l=divs[k][j];
                if(l>1 && (gcd(l,U/m)!=1 || blocked(t,l)))continue;
                struct Move v;
                children(&v,t,y,p,l*m);
                int reject=0;
                for(int b=0;b<v.n;b++)if(survives(t+1,v.y[b],v.p[b])){reject=1;break;}
                if(reject){
                    if(l==1)return -2;
                    int q=largest[l];
                    if(nb[q]!=turn){nb[q]=turn;bancount[q]=0;}
                    int left=q-bancount[q];
                    if(left<=1)return 0;
                    prob*=((double)left-1)/left;
                    if(prob<cut || nban>=MAXBANS)return 0;
                    banned[q][(t+MAXH)%qstep[q]]=turn;
                    ++bancount[q];
                    forbP[nban]=q;forbV[nban++]=mod(t,powq[q]);
                }else{
                    for(int b=0;b<v.n;b++)put(next,v.y[b],v.p[b]);
                }
            }
        }
    }
    if(S[(H+end)&1].n)return -2;
    return prob;
}
static int A[MAXBANS],V[MAXBANS],bn,ba,bh,bj,bw;
static double best;
static void tryone(int r,int a,int h,int j) {
    double p=search(r,a,h,j,best);
    if(p>best || (p==best && p>0 && work<bw)){
        best=p;bn=nban;ba=a;bh=h;bj=j;bw=work;
        for(int i=0;i<nban;i++){A[i]=forbP[i];V[i]=forbV[i];}
    }
}
int main(int argc,char **argv){
    if(argc<6)return 1;
    int u=atoi(argv[1]),lo=atoi(argv[2]),hi=atoi(argv[3]),ph=atoi(argv[4]),maxw=atoi(argv[5]);
    if(u<=0 || !(u&1) || u>100000000 || lo<0 || hi>=2*u|| ph<1 || maxw>MAXH || maxw<8)return 2;
    setup(u);
    double sum[2]={0,0};
    int found=0;
    int hs[]={24,40,56,80,116,160,224,256};
    printf("# U=%d interval=%d-%d choices=%d max=%d\n",u,lo,hi,ph,maxw);
    for(int r=lo;r<=hi;r++){
        best=0;
        begin(r,maxw);
        for(int k=0;k<8;k++){
            int H=hs[k]<maxw?hs[k]:maxw;
            for(int z=0;z<ph;z++){
                int a=2*z+1-(r&1);
                tryone(r,a,H,H);
                if(best==1)break;
            }
            if(best==1||H==maxw)break;
        }
        if(best>0){
            sum[r&1]+=best;found++;
            printf("%d %d %d %d %d %.15f",r,ba,bh,bj,bw,best);
            for(int i=0;i<bn;i++)printf(" %d:%d",A[i],V[i]);
            printf("\n");
        }
        if(!(r%100)){printf("# progress %d %d %.10f %.10f\n",r,found,sum[0],sum[1]);fflush((void*)0);}
    }
    printf("# end %d %d %.10f %.10f\n",hi,found,sum[0],sum[1]);
    return 0;
}

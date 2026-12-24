/* Search for congruence classes on which all incoming projected
   trajectories die before the origin. The Lean proof checks the result
   independently. Build with clang -O3. No library headers required. */
extern int printf(const char *,...);
extern int atoi(const char *);
extern long long atoll(const char *);
extern int fflush(void *);
enum { MAXH = 1800, MAXY=6*(MAXH+7), MAXN=2*MAXY };
typedef unsigned long long U;
static int gcd(int a, int b) {
  while(b){int c=a%b;a=b;b=c;}
  return a;
}
static int odd(int a) {return a/(a&-a);}
static int len[MAXY],mv[MAXY][65],val[MAXY],truncs[MAXY][65];
static int sa[MAXN],sb[MAXN],seen[MAXN],rep;
static void init(int H,U M) {
  for(int y=1;y<6*(H+7);y++){
    int q=odd(y); val[y]=gcd(q,(int)(M%q));
    len[y]=0;
    for(int d=1;d<=q;d+=2) if(q%d==0){
       int k=len[y]++;
       mv[y][k]=d;truncs[y][k]=gcd(d,val[y]);
    }
  }
}
#define ADD(u,p) do{int v_=(u)*2+(p); if(v_<cap&&seen[v_]!=rep){seen[v_]=rep;w[n++]=v_;}}while(0)
static int test(int R,int t,int H,int low) {
  int *s=sa,*w=sb;
  int cnt=12*(H+7)-2;
  for(int i=0;i<cnt;i++)s[i]=i+2;
  for(int j=H;j>=low;j--){
    int n=0,A=(t+j)&(-t-j);if(A==0)A=1<<28;
    int cap=12*(j+6);
    rep++;
    for(int i=0;i<cnt;i++){
      int y=s[i]>>1,p=s[i]&1;
      if(!p&&A>1&&(y&1))continue;
      int m=val[y]==1?1:gcd(val[y],R+j);
      for(int k=0;k<len[y];k++){
        if(truncs[y][k]!=m)continue;
        int a=mv[y][k],v=y/a;
        if(p||A==1){
           if(a==1)ADD(y+j,p^((j+1)&1)); else ADD(v,p);
        }else{
           for(int d=2;d<=A&&!(v&1);d*=2){
             v>>=1;
             ADD(v,1);
             if(d==A)ADD(v,0);
           }
        }
      }
    }
    if(n==0)return j+1;
    if(rep>2000000000){for(int a=0;a<MAXN;a++)seen[a]=0;rep=0;}
    int *u=s;s=w;w=u;cnt=n;
  }
  return -cnt;
}
int main(int argc,char**argv){
  if(argc<6)return 1;
  int H=atoi(argv[1]),L=atoi(argv[2]),Upp=atoi(argv[3]),T=atoi(argv[4]),low=argc>6?atoi(argv[6]):1;
  U M=(U)atoll(argv[5]);
  if(H>MAXH||H<1||L<0||L>=Upp||Upp>1000000000||T>65536||low<0)return 2;
  init(H,M);
  int mode=argc>7?atoi(argv[7]):0;
  int hits=0;int count=0, best=0;
  for(int r=L;r<Upp;r+=mode?2:1){
    int z=-MAXN,bt=0;
    for(int t=(r+1)&1;t<T;t+=2){
      int zz=test(r,t,H,low);
      if(zz>z){z=zz;bt=t;}
      if(zz>0)break;
    }
    if(z>0){
      hits++;
      if(mode==2||hits<=10||z>best){ printf("R=%d t=%d j=%d\n",r,bt,z-1);fflush((void*)0);}
      best=z>best?z:best;
    }
    count+=z>0?0:-z;
  }
  printf("%d hits among %d, remaining states %d\n",hits,mode?(Upp-L+1)/2:Upp-L,count);
  return 0;
}

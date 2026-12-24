extern int printf(const char*,...);
extern int atoi(const char*);
typedef unsigned long long U;
static inline U gcd(U a,U b) {while (b){U t=a%b;a=b;b=t;}return a;}
int main(int argc, char **args) {
  if(argc!=3)return 2;
  int N=atoi(args[1]);int steps=atoi(args[2]);U examined=0,follow=0,unknown=0;
  if(N<1 || N>1000000000 || steps<1 || steps>10000)return 2;
  for(int m=1;m<=N;m+=2){
    /* If m>=11 the maximum is an additive output. Thus b<m,
       gcd(m-1,b)=1. The next step must have gcd>1. */
    for(int b=1;b<=m;b+=2){
      if(m>=11 && (b>=m-1 || gcd(m,b)==1 || gcd(m-1,b)!=1))continue;
      ++examined;
      U x=b,y=m;
      int i=1;
      for(;i<=steps;i++){
        ++follow;
        U g=gcd(x,y);U z=g+(x+y)/g;
        if(z>m)break;
        x=y;y=z;
        if(x==b && y==m){printf("FOUND %d %d %d\n",b,m,i);return 1;}
      }
      if(i>steps)++unknown;
    }
  }
  printf("N %d steps %d  tested %llu  iter %llu  survived %llu\n",N,steps,examined,follow,unknown);
  return unknown?3:0;
}

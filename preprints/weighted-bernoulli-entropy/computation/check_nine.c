/* Integer verification for nine positive weights. C11, unsigned long long
   and signed long long have 64 bits, int has 32 bits. The Python driver
   creates one native-endian input at a time. Build this file by itself. */
#define CHECK_NINE
#include "fibers.c"
#ifdef MINIMAL_CRT
extern U fread(void*,U,U,void*);
extern int feof(void*);
#endif
_Static_assert(sizeof(int)==4 && sizeof(I)==8 && sizeof(U)==8,"word sizes");
enum { T=25, P=19, HASH=1<<P, MAX_PROFILE=160000 };
static I prices[L][L][T],bounds[MAX_PROFILE][T],slack[T];
static U label[L],keys[HASH];
static int table[HASH],used[MAX_PROFILE],profiles;
static U checks,seen;
static int find_key(U x){
    int pos=(x*11400714819323198485ULL)>>(64-P);
    while(keys[pos] && keys[pos]!=x)pos=(pos+1)&(HASH-1);
    return pos;
}
static void get_table(const char *path,int tag){
    void *f=fopen(path,"rb");check(f);
    int head[5];check(fread(head,4,5,f)==5);
    check(head[0]==tag && head[1]==n && head[2]==T);
    profiles=head[3];
    check(0<profiles && profiles<=MAX_PROFILE);
    int rows=head[4];check(rows>=n && rows<=n*(n+1)/2);
    check(fread(label,8,n,f)==(U)n);
    for(int i=0;i<n;i++){
        int k=form[i][0];
        check(k>=0 && k<=9);
        int x=i,b=1;
        for(int j=d-1;j>=0;j--){
            int y=x%(c[j]+1);x/=c[j]+1;
            for(int a=1;a<=y;a++)b=b*(c[j]+1-a)/a;
        }
        check(x==0 && b<=126 && label[i]==((U)b<<(7*k)));
    }
    int last=-1,diagonal=0;
    for(int a=0;a<rows;a++){
        int ij[2];check(fread(ij,4,2,f)==2);
        int i=ij[0],j=ij[1];
        check(0<=i && i<=j && j<n && n*i+j>last);
        last=n*i+j;diagonal+=(i==j);
        check(fread(prices[i][j],8,T,f)==T);
        for(int h=0;h<T;h++){
            I val=prices[i][j][h];
            check(val>-(1LL<<44) && val<(1LL<<44));
            prices[j][i][h]=val;
        }
    }
    check(diagonal==n);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int h=0;h<T;h++)
        check(prices[i][j][h]==prices[n-1-i][n-1-j][h]);
    for(int j=0;j<profiles;j++){
        U x;check(fread(&x,8,1,f)==1 && x!=0);
        int pos=find_key(x);check(keys[pos]==0);
        keys[pos]=x;table[pos]=j;
        check(fread(bounds[j],8,T,f)==T);
        for(int h=0;h<T;h++)check(bounds[j][h]>-(1LL<<50) && bounds[j][h]<(1LL<<50));
    }
    for(int h=0;h<T;h++)slack[h]=(1LL<<62);
    char t;
    check(fread(&t,1,1,f)==0 && feof(f));check(fclose(f)==0);
}
/* Every entry is smaller than 2^44 in absolute value and at most
   512*513/2 entries are added, so all signed operations are exact. */
static void receive(const Set *s){
    I sum[T]={0};
    U code=0;
    for(int u=0;u<s->n;u++){
        int i=s->a[u];
        code+=label[i];
        for(int v=0;v<=u;v++){
            I *b=prices[i][s->a[v]];
            for(int h=0;h<T;h++)sum[h]+=b[h];
        }
    }
    int pos=find_key(code);
    check(code!=0 && keys[pos]==code);
    int t=table[pos];used[t]=1;
    for(int h=0;h<T;h++){
        I gap=bounds[t][h]-sum[h];
        if(gap<0){
            printf("negative slack %lld node %d labels",gap,h);
            for(int u=0;u<s->n;u++)printf(" %d",s->a[u]);
            printf("\n");exit(3);
        }
        if(gap<slack[h])slack[h]=gap;
    }
    /* An additive checksum, independent of the order of the fibers and
       of the order within each fiber. Not used in the inequality proof. */
    U f=1;
    for(int u=0;u<s->n;u++)f*=1000000007ULL+2*(U)s->a[u];
    checks+=f;seen++;
}
static void finish_table(void){
    check(seen>0 && (U)show==seen);
    for(int j=0;j<profiles;j++)check(used[j]);
    printf("{\"checksum\":\"%llu\",\"slack\":[",checks);
    for(int h=0;h<T;h++)printf("%s%lld",h?",":"",slack[h]);
    printf("],\"profiles\":%d}\n",profiles);
}

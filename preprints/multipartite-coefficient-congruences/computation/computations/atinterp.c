/* Independent normalized Lagrange interpolation for A(6,4) modulo 121.
   Standard C99. No input, no dynamic allocation. */
#if defined(LEAN_BUNDLED)
extern int printf(const char *,...);
#else
#include <stdio.h>
#endif
enum {K=6, M=4, L=11, COUNT=1001, MOD=121};
typedef struct { int z[M], weight, mask; } Row;
static Row R[COUNT];
static int start[L+1], pw[COUNT][COUNT], rows[K], inv[MOD], nr;
static int residue;
static long long leaves;

static int norm(int x){ return (x%MOD+MOD)%MOD; }
static int fact(int x){
    int a=1;
    while(x>1) a=norm(a*x--);
    return a;
}
/* List the multiset for one part. Positions inside the part are labelled:
   multiply the product of the node weights by the multinomial factor. */
static void init(void){
    for(int i=1;i<MOD;i++)
        for(int j=1;j<MOD;j++) if(norm(i*j)==1) inv[i]=j;
    for(int a=0;a<L;a++){
        start[a]=nr;
        for(int b=a;b<L;b++) for(int c=b;c<L;c++) for(int d=c;d<L;d++){
            Row x={{a,b,c,d},fact(M),0};
            int freq[L]={0};
            for(int t=0;t<M;t++){
                int i=x.z[t];
                int sign=(L-1-i)%2?-1:1;
                int den=norm(sign*fact(i)*fact(L-1-i));
                x.weight=norm(x.weight*inv[den]);
                x.mask|=1<<i;
                ++freq[i];
            }
            for(int i=0;i<L;i++) x.weight=norm(x.weight*inv[fact(freq[i])]);
            R[nr++]=x;
        }
    }
    start[L]=nr;
    for(int i=0;i<nr;i++) for(int j=i+1;j<nr;j++){
        int u=1;
        for(int a=0;a<M;a++) for(int b=0;b<M;b++) u=norm(u*(R[i].z[a]-R[j].z[b]));
        pw[i][j]=u;
    }
}
static void visit(int level,int first,int used,int u){
    if(level==K){
        leaves++;
        residue=norm(residue+u);
        return;
    }
    /* Leave at least one unused node larger than this minimum per future part. */
    for(int a=first;a<=L-(K-level);a++) if(!(used&(1<<a))){
        for(int j=start[a];j<start[a+1];j++) if(!(used&R[j].mask)){
            int m=used|R[j].mask, n=0;
            for(int b=a+1;b<L;b++) n+=!(m&(1<<b));
            if(n<K-level-1) continue;
            int v=norm(u*R[j].weight);
            for(int h=0;h<level;h++) v=norm(v*pw[rows[h]][j]);
            rows[level]=j;
            visit(level+1,a+1,m,v);
        }
    }
}
int main(void){
    init();
    if(nr!=COUNT) return 2;
    visit(0,0,0,1);
    printf("rows=%d assignments=%lld A(%d,%d) mod %d = %d\n",
            nr,leaves,K,M,MOD,residue);
    return residue!=77 || leaves!=20859762;
}

/* Exact arithmetic for the path interpolation test. C99, no external libraries.
   One call at a time per process (scratch arrays are reused).
   All entries are in [0,1008]. An inner product has at most 772 terms,
   so its sum is at most 785000000 < 2^31. */
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
#define MAXB 256
#define N (3*MAXB+4)
#define P 1009
static int A[N][N], K[N][N], W[N][N], G[N][N];
static int I[P], piv[N], used[N];
static int imul(int a, int b){return a*b%P;}
static int kernel(int m,int n){
    int cnt=0, dim=0;
    for(int j=0;j<n;j++){
        used[j]=0;
        int p=cnt;
        while(p<m && !A[p][j])p++;
        if(p==m)continue;
        piv[cnt]=j;
        used[j]=1;
        int v=I[A[p][j]];
        for(int k=j;k<n;k++){
            int a=A[p][k];
            A[p][k]=A[cnt][k];
            A[cnt][k]=imul(a,v);
        }
        for(int i=cnt+1;i<m;i++){
            int t=P-A[i][j];
            if(t==P)continue;
            for(int k=j;k<n;k++)A[i][k]=(A[i][k]+t*A[cnt][k])%P;
        }
        cnt++;
    }
    for(int j=0;j<n;j++)if(!used[j]){
        int *u=K[dim++];
        for(int t=0;t<n;t++)u[t]=(t==j);
        for(int k=cnt-1;k>=0;k--){
            int l=piv[k], s=0;
            for(int i=l+1;i<n;i++)s+=A[k][i]*u[i];
            u[l]=(P-s%P)%P;
        }
    }
    return dim;
}
static void copy_vec(int n, int *dst, const int *src){
    for(int t=0;t<n;t++)dst[t]=src[t];
}
/* Evaluate x on the first argument, y on the second, in the W basis. */
static int local_space(int b,int w,int *x,int *y){
    for(int a=0;a<w;a++){
        for(int i=0;i<3;i++){
            int t=0;
            for(int j=0;j<b;j++)t+=y[j]*W[a][i*b+j];
            A[i][a]=t%P;
        }
        for(int j=0;j<b;j++){
            A[3+j][a]=(x[0]*W[a][j]+x[1]*W[a][b+j]+x[2]*W[a][2*b+j])%P;
        }
    }
    return kernel(b+3,w);
}
/* The input consists of the r rows of X, then the r rows of Y.
   Return 0 for success. Every failure rejects that set of points. */
API int subrank(int b,int r,int s,int *input,int *stats){
    if(b<3 || b>MAXB || r<b || r>=2*b-1 || s<1 || s>MAXB)return -1;
    int w=3*b-r,h=2*b-1-r;
    if(h<1 || h>=w || r*h<s*w || r>=N || w+h>=N)return -2;
    for(int i=0;i<r*(b+3);i++)if(input[i]<0 || input[i]>=P)return -3;
    I[1]=1;
    for(int j=2;j<P;j++)I[j]=P-imul(P/j,I[P%j]);
    int *X=input, *Y=X+3*r;
    for(int t=0;t<r;t++)for(int i=0;i<3;i++)for(int j=0;j<b;j++)
        A[t][i*b+j]=imul(X[3*t+i],Y[t*b+j]);
    if(kernel(r,3*b)!=w)return 1;
    for(int i=0;i<w;i++)copy_vec(3*b,W[i],K[i]);
    /* For (b,r,s)=(5,7,1), test all seven local spaces with one full row. */
    if(s==1 && b==5 && r==7){
        int total=0;
        for(int t=0;t<r;t++){
            if(local_space(b,w,X+3*t,Y+b*t)!=h)return 2;
            for(int i=0;i<h;i++)copy_vec(w,G[total++],K[i]);
        }
        for(int i=0;i<total;i++)copy_vec(w,A[i],G[i]);
        stats[0]=0;
        return kernel(total,w)==0 ? 0 : 8;
    }
    int t=0, count=0;
    for(int g=0;g<s;g++){
        int end=(g+1)*w;
        while(t<r && (t+1)*h<=end){
            if(local_space(b,w,X+3*t,Y+b*t)!=h)return 2;
            if(count+h>w)return 3;
            for(int j=0;j<h;j++)copy_vec(w,G[count++],K[j]);
            t++;
        }
        int split=t<r && t*h<end;
        if(split){
            if(local_space(b,w,X+3*t,Y+b*t)!=h)return 2;
            for(int j=0;j<h;j++)copy_vec(w,G[count+j],K[j]);
            t++;
        }
        int rows=count+(split?h:0);
        /* Transpose the sum of the incoming space, all complete slots,
           and the possible outgoing slot. Null vectors are relations. */
        for(int i=0;i<w;i++)for(int j=0;j<rows;j++)A[i][j]=G[j][i];
        int rem=kernel(w,rows);
        /* For any right-hand side in this block we can solve for the
           incoming freedom, whole slots and possibly the new slot. */
        if(rows<w || rem!=rows-w)return 4;
        if(!split && rem!=0)return 5;
        if(split){
            /* The coefficients on the outgoing slot must distinguish
               every relation. Keep those coefficients before reusing K. */
            static int out[N][N];
            for(int i=0;i<rem;i++)copy_vec(h,out[i],K[i]+count);
            for(int j=0;j<h;j++)for(int i=0;i<rem;i++)A[j][i]=out[i][j];
            if(kernel(h,rem)!=0)return 6;
            /* G may overlap the new rows, so buffer them in A. */
            for(int i=0;i<rem;i++)for(int j=0;j<w;j++){
                int a=0;
                for(int v=0;v<h;v++)a+=out[i][v]*G[count+v][j];
                A[i][j]=a%P;
            }
            for(int i=0;i<rem;i++)copy_vec(w,G[i],A[i]);
        }
        stats[g]=count=rem;
    }
    /* Surpluses at the rightmost edge are free. Verify that every
       unused slot still has the expected local dimension. */
    for(;t<r;t++)if(local_space(b,w,X+3*t,Y+b*t)!=h)return 7;
    return 0;
}

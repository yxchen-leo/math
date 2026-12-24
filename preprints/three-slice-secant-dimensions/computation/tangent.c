/* Tangent test on the original 3bc coordinates over F_1009.
   All storage is reused; one call at a time. Portable C99. */
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
enum {p=1009,N=1440};
static int columns[N][N], buf[N], active[N];
static int push(int n){
    for(int j=0;j<n;j++) if(buf[j]) {
        if(!active[j]){
            int a=buf[j],inv=1;
            for(int i=1;i<p-1;i++)inv=inv*a%p;
            for(int l=j;l<n;l++)columns[j][l]=buf[l]*inv%p;
            active[j]=1;
            return 1;
        }
        int factor=p-buf[j];
        for(int l=j;l<n;l++)buf[l]=(buf[l]+factor*columns[j][l])%p;
    }
    return 0;
}
API int run_tangent(int b,int c,int r,const int *data,int *ranks){
    if(b<3 || b>12 || c<b || c>37 || r<1 || r>36)return -1;
    int n=3*b*c,d=0;
    if(n>N)return -2;
    for(int j=0;j<n;j++)active[j]=0;
    for(int i=0;i<r;i++){
        const int *x=data+i*(3+b+c), *y=x+3, *z=y+b;
        for(int a=0;a<3+b+c;a++)if(x[a]<0 || x[a]>=p)return -3;
        for(int a=0;a<3+b+c && d<n;a++){
            for(int j=0;j<n;j++)buf[j]=0;
            if(a<3){
                for(int j=0;j<b;j++)for(int k=0;k<c;k++)
                    buf[(a*b+j)*c+k]=y[j]*z[k]%p;
            }else if(a<3+b){
                for(int h=0;h<3;h++)for(int k=0;k<c;k++)
                    buf[(h*b+a-3)*c+k]=x[h]*z[k]%p;
            }else{
                for(int h=0;h<3;h++)for(int j=0;j<b;j++)
                    buf[(h*b+j)*c+a-3-b]=x[h]*y[j]%p;
            }
            d+=push(n);
        }
        ranks[i]=d;
    }
    return 0;
}

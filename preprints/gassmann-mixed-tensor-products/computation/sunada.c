/* C99. Check the two permutation characters for SL(4,3) and PSL(4,3).
   The group-theoretic tensor-square identification is proved separately. */
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
static int det3(const int *a, const int *b, const int *c, int i,int j,int k){
    return a[i]*(b[j]*c[k]-b[k]*c[j])
         - a[j]*(b[i]*c[k]-b[k]*c[i])
         + a[k]*(b[i]*c[j]-b[j]*c[i]);
}
static int fixed_vec(int a[4][4],int scalar){
    int B[4][4],r=0;
    for(int i=0;i<4;i++)for(int j=0;j<4;j++)
        B[i][j]=(a[i][j]+(i==j?3-scalar:0))%3;
    for(int j=0;j<4;j++){
        int k=r;
        while(k<4 && !B[k][j])k++;
        if(k==4)continue;
        for(int l=j;l<4;l++){
            int t=B[k][l]; B[k][l]=B[r][l]; B[r][l]=t;
        }
        for(int i=r+1;i<4;i++){
            int t=(B[i][j]*B[r][j])%3; /* 1 and 2 are their own inverses */
            for(int l=j;l<4;l++)B[i][l]=(6+B[i][l]-t*B[r][l])%3;
        }
        r++;
    }
    int z=1;
    for(int i=r;i<4;i++)z*=3;
    return z-1;
}
API int check(int stats[8],int hist[81][41]){
    int vec[81][4],a[4][4];
    for(int i=0;i<81;i++){
        int t=i;
        for(int j=0;j<4;j++){vec[i][j]=t%3;t/=3;}
    }
    for(int i=0;i<8;i++)stats[i]=0;
    for(int i=0;i<=80;i++)for(int j=0;j<=40;j++)hist[i][j]=0;
    for(int i=1;i<81;i++)for(int j=1;j<81;j++)for(int k=1;k<81;k++){
        int *x=vec[i], *y=vec[j], *z=vec[k];
        int c0=-det3(x,y,z,1,2,3), c1=det3(x,y,z,0,2,3);
        int c2=-det3(x,y,z,0,1,3), c3=det3(x,y,z,0,1,2);
        if(!(c0%3||c1%3||c2%3||c3%3))continue;
        for(int l=1;l<81;l++){
            int *w=vec[l];
            if((c0*w[0]+c1*w[1]+c2*w[2]+c3*w[3]+300)%3!=1)continue;
            for(int s=0;s<4;s++){
                a[0][s]=x[s]; a[1][s]=y[s]; a[2][s]=z[s]; a[3][s]=w[s];
            }
            int vp=fixed_vec(a,1),vm=fixed_vec(a,2),dp=0,dm=0;
            /* Independent check by enumerating the 80 nonzero row vectors. */
            for(int b=1;b<81;b++){
                int p=1, m=1;
                for(int s=0;s<4&&(p||m);s++){
                    int u=vec[b][0]*x[s]+vec[b][1]*y[s]+vec[b][2]*z[s]+vec[b][3]*w[s];
                    p&=u%3==vec[b][s];m&=(u+vec[b][s])%3==0;
                }
                dp+=p;dm+=m;
            }
            if(vp!=dp || vm!=dm || ((vp+vm)&1))return -1;
            hist[vp][(vp+vm)/2]++;
            int hv=!(y[0]||z[0]||w[0]),kv=!(x[1]||x[2]||x[3]);
            stats[0]++;
            stats[1]+=hv && x[0]==1;
            stats[2]+=kv && x[0]==1;
            stats[3]+=hv;stats[4]+=kv;
            stats[5]+=vp;
            stats[6]+=(vp+vm)/2;
            stats[7]+=vp==80;
        }
    }
    return 0;
}

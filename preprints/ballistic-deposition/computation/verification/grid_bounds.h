/* Neighborhood lower bounds and degree-sum upper bounds on the integer grid.
   Include after declaring Int, check(), smaller(), bigger(). */
enum { MaxDim=7, MaxSites=1800, MaxMarks=80 };
static int H[MaxDim+1][MaxMarks+1];
static int E[MaxDim+1][MaxMarks+1][MaxSites+1];
static int arm[MaxMarks+1][MaxMarks+1];
static int parts[MaxSites+1][MaxSites+1];

static void dimensions(int d,int K,int M) {
    check(d>=2 && d<=MaxDim && K>=1 && K<=MaxMarks && K<=M && M<=MaxSites);
    for (int i=1;i<=M;i++) E[1][0][i]=2*(i-1);
    for (int k=1;k<=K;k++) {
        H[1][k]=k+2;
        for (int i=0;i<=M;i++) E[1][k][i]=i<k+2 ? -1000000 : 2*(i-1);
    }

    for (int h=2;h<=d;h++) {
        /* A sum of lower-dimensional slices, each of size at most a. */
        for (int r=1;r<=M;r++) parts[0][r]=-1000000;
        for (int a=1;a<=M;a++) {
            for (int r=1;r<=M;r++) {
                parts[a][r]=parts[a-1][r];
                if (r>=a)
                    parts[a][r]=(int)bigger(parts[a][r],E[h-1][0][a]+parts[a][r-a]);
            }
        }
        for (int i=1;i<=M;i++) {
            int best=0;
            for (int a=1;a<=i;a++)
                best=(int)bigger(best,E[h-1][0][a]+2*(i-a)+parts[a][i-a]);
            E[h][0][i]=best;
            check(0<=best && best<=2*h*i);
        }

        /* Neighborhood contribution on one side of the central slice. */
        for (int a=1;a<=K;a++) {
            arm[a][0]=a;
            for (int r=1;r<=K;r++) {
                int best=1000000;
                for (int b=1;b<=r && b<=a;b++) {
                    int cost=(int)bigger(a,H[h-1][b])+arm[b][r-b];
                    best=(int)smaller(best,cost);
                }
                arm[a][r]=best;
            }
        }
        for (int k=1;k<=K;k++) {
            int m=(int)bigger(1,k-E[h][0][k]/(2*h));
            int best=1000000;
            for (int a=m;a<=k;a++) {
                for (int r=0;r<=k-a;r++)
                    best=(int)smaller(best,H[h-1][a]+arm[a][r]+arm[a][k-a-r]);
            }
            int z=(int)smaller(k,2*h);
            int simple=2*h*z+1-z*(z-1)/2;
            H[h][k]=(int)bigger(simple,bigger(best,H[h][k-1]));
            check(H[h][k]<=H[h][k-1]+2*h+(k==1));
            for (int l=0;l<=M;l++) {
                int high=-1000000;
                if (l>=H[h][k]) {
                    for (int a=H[h-1][m];a<=l-2*m;a++) {
                        int r=l-a, cap=(int)smaller(a,r-m);
                        int value=E[h-1][m][a]+2*r+parts[cap][r];
                        high=(int)bigger(high,value);
                    }
                    int p=0;
                    while ((2<<p)<=l) p++;
                    int entropy=(8*((p+2)*l-(2<<p))-6*h*k)/8;
                    high=(int)smaller(high,smaller(E[h][k-1][l],entropy));
                }
                E[h][k][l]=high;
            }
        }
    }
}

/* Integer bounds for the two highest score layers.
   Compile as C99, for instance with cc -std=c99 -O3 two_layers.c -o two_layers.
   No floating-point operations or input files.  See TwoLayers.md. */
#ifdef LEAN_BUNDLED
extern int printf(const char *, ...);
extern void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#endif

typedef long long Int;
enum { MAX_L = 205000, MAX_K = 2500 };
static const Int scale = 10000000000000LL;
static Int row[MAX_L], edges[MAX_L], base[MAX_K], raw[MAX_L];

static void check(int ok) {
    if (!ok) {
        printf("failed internal bound\n");
        exit(2);
    }
}

static Int high(Int a, Int b) { return a > b ? a : b; }
static Int low(Int a, Int b) { return a < b ? a : b; }
static Int up(Int a, Int b) { return a < 0 ? a / b : (a + b - 1) / b; }

static int neighborhood(int n, int k) {
    int h = (int)low(n,k);
    return 1 + n*h - h*(h-1)/2;
}

static Int bound(int d, int K, int L, int iterations) {
    int n = 2*d;
    check(30 <= d && d <= 169 && n < K && K < MAX_K);
    check(n+K < L && neighborhood(n,K) <= L && L < MAX_L);
    for (int i = 1, p = 0; i <= L; i++) {
        if (i == (2 << p)) p++;
        edges[i] = (p+2)*i - (2 << p);
        check(0 <= edges[i] && edges[i] <= 19*i);
    }
    for (int i = 0; i < K; i++) base[i] = 0;
    Int time = 0;
    for (int step = 0; step < iterations; step++) {
        for (int k = K; k >= 1; k--) {
            int r = (int)low(n,k-1);
            Int constant = scale + k*base[k-1];
            if (r > 0) {
                Int variation = base[k-1-r]-base[k-1];
                constant += up(variation * low(edges[k],k*r), r);
            }

            int first = neighborhood(n,k);
            if (k == K) {
                for (int j = first; j <= L; j++) row[j] = up(constant,k);
            } else {
                int next = neighborhood(n,k+1);
                for (int j = first; j <= L; j++) {
                    int left = (int)high(next,j), right = (int)low(j+n,L);
                    int width = j+n-left;
                    Int total = low(high(0,edges[j]-n*k),(j-k)*width);
                    Int gap = row[left]-row[right];
                    check(j > k && width > 0 && 0 <= gap && gap < scale/5);
                    Int extra = up(total*gap,width);
                    raw[j] = up(constant+(j-k)*row[right]+extra,j);
                }

                /* Convex nonincreasing majorant, constant at and beyond L. */
                row[L] = raw[L];
                Int slope = 0;
                for (int j = L-1; j >= first; j--) {
                    slope = high(slope,raw[j]-raw[j+1]);
                    row[j] = row[j+1]+slope;
                    check(row[j] >= raw[j] && row[j] < scale/4 && row[j] > -scale/4);
                }
            }
            check(row[L] > -scale/4 && row[first] < scale/4);
        }

        /* Bound using the old base before normalizing for the next run. */
        time = 0;
        for (int i = 0; i < K; i++) {
            time = high(time,row[n+1+i]-base[i]);
            base[i] = row[n+1+i]-row[n+1];
            check(-scale/4 < base[i] && base[i] <= 0);
        }
    }
    check(time > 0);
    return time;
}

int main(void) {
    const int dims[] = {30,31,32,33,34,36,38,40,42,45,48,52,55,59,64,70,77,85,
                        95,107,122,140,163,0};
    for (int i = 0; dims[i]; i++) {
        int d = dims[i], n = 2*d;
        int K = (d < 38 ? 6 : d < 51 ? 4 : 3)*n/2;
        int L = (d < 33 ? 8 : d < 38 ? 6 : d < 51 ? 4 : 3)*n*n/4;
        int iterations = d < 51 ? 4 : 3;
        printf("%d %lld\n",d,bound(d,K,L,iterations));
    }
    return 0;
}

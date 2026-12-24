/* Counts in blocks of one million using a six-digit suffix.
   The Python caller supplies zeroed counters and all working storage. */
typedef unsigned char byte;
typedef unsigned short word;
typedef unsigned int uint;
typedef unsigned long long wide;
#ifdef _WIN32
#define EXPORT __declspec(dllexport)
#ifdef NO_C_RUNTIME
int __stdcall DllMainCRTStartup(void *module, uint reason, void *context) { return 1; }
#endif
#else
#define EXPORT
#endif

enum { BLOCK=1000000, SUMS=55, CODES=21*49*9 };

static int valuation(uint n, uint p, int cap) {
    int i=0;
    while (i<cap && n%p==0) {
        ++i;
        n/=p;
    }
    return i;
}

/* For sums 36 and 45, x=9z, so z=floor(low/9)+ceil(high*10^6/9).
   Other applications have no need to test divisibility by 3. */
EXPORT void prepare(uint length, uint use_nine, byte *digits, word *lo, word *hi, byte *group) {
    digits[0]=0;
    for (uint j=1;j<length;j++) digits[j]=digits[j/10]+j%10;
    for (uint j=0;j<BLOCK;j++) {
        int c=valuation(j,2,6)+7*valuation(j,5,2);
        lo[j]=c+21*(j%49+49*(use_nine ? j/9%9 : 0));
    }
    for (uint j=0;j<length;j++) {
        wide z=(wide)j*BLOCK;
        hi[j]=z%49+49*(use_nine ? (z+8)/9%9 : 0);
    }
    uint classes=use_nine ? 441 : 49;
    for (uint h=0;h<classes;h++) {
        for (uint l=0;l<classes;l++) {
            int v3=use_nine ? valuation(h/49+l/49,3,2) : 0;
            int v7=valuation(h%49+l%49,7,2);
            for (int k=0;k<21;k++) group[h*CODES+l*21+k]=k+21*(v7+3*v3);
        }
    }
}

/* For m=1 or 11, precompute the number of suffixes in each class. */
EXPORT void base_hist(uint m, uint size, uint width, uint groups, int s, int t,
                      const byte *digits, const word *lo, const word *hi,
                      const byte *group, uint *bins, uint *result) {
    uint classes=groups==189 ? 441 : 49;
    for (uint h=0;h<classes;h++) {
        uint *hist=bins+h*m*SUMS*groups;
        const byte *lookup=group+h*CODES;
        for (uint j=0;j<BLOCK;j++) {
            hist[((j%m)*SUMS+digits[j])*groups+lookup[lo[j]]]++;
        }
    }
    for (uint j=0;j<size;j++) {
        uint rem=(m-(wide)j*BLOCK%m)%m;
        const uint *hist=bins+(hi[j]*m+rem)*SUMS*groups;
        uint *out=result+(j/width)*2*groups;
        for (int channel=0;channel<2;channel++,out+=groups) {
            int need=(channel==0 ? s : t)-digits[j];
            if (need<0 || need>=SUMS) continue;
            const uint *part=hist+need*groups;
            for (uint k=0;k<groups;k++) out[k]+=part[k];
        }
    }
}

/* Bucket suffixes by digit sum and residue, then visit only matches. */
EXPORT void mult_hist(uint m, uint size, uint width, uint groups, int s, int t,
                      const byte *digits, const word *lo, const word *hi,
                      const byte *group, uint *offsets, word *codes, uint *result) {
    for (uint j=0;j<BLOCK;j++) offsets[digits[j]*m+j%m]++;
    uint total=0;
    for (uint i=0;i<SUMS*m;i++) {
        total+=offsets[i];
        offsets[i]=total;
    }
    offsets[SUMS*m]=total;
    for (uint j=0;j<BLOCK;j++) codes[--offsets[digits[j]*m+j%m]]=lo[j];
    uint rem=0, jump=BLOCK%m;
    for (uint j=0;j<size;j++) {
        const byte *lookup=group+hi[j]*CODES;
        uint *out=result+(j/width)*2*groups;
        for (int channel=0;channel<2;channel++,out+=groups) {
            int need=(channel==0 ? s : t)-digits[j];
            if (need<0 || need>=SUMS) continue;
            uint bucket=need*m+rem;
            uint end=offsets[bucket+1];
            for (uint i=offsets[bucket];i<end;i++) out[lookup[codes[i]]]++;
        }
        rem=rem>=jump ? rem-jump : rem+m-jump;
    }
}

EXPORT wide triple_count(uint m, uint size, const byte *digits, int target, uint *offsets) {
    if (m>80000) {
        wide n=0;
        for (wide x=m;x<(wide)size*BLOCK;x+=m) {
            if (digits[x/BLOCK]+digits[x%BLOCK]==target) ++n;
        }
        return n;
    }
    for (uint j=0;j<BLOCK;j++) offsets[digits[j]*m+j%m]++;
    uint rem=0, jump=BLOCK%m;
    wide total=0;
    for (uint j=0;j<size;j++) {
        int need=target-digits[j];
        if (need>=0 && need<SUMS) total+=offsets[need*m+rem];
        rem=rem>=jump ? rem-jump : rem+m-jump;
    }
    return total;
}

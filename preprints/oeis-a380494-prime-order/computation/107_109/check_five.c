/* Independent check for d=37 using a five-digit suffix and x/9 modulo W. */
typedef unsigned char U8;
typedef unsigned short U16;
typedef unsigned int U32;
typedef unsigned long long U64;
#ifdef _WIN32
#define API __declspec(dllexport)
#ifdef NO_C_RUNTIME
int __stdcall DllMainCRTStartup(void *a,U32 b,void *c){return 1;}
#endif
#else
#define API
#endif
enum {L=100000,W=7761600,C=378,PERIOD=87318};

API void build(U8 *digits, U16 *classify, U32 n) {
    digits[0]=0;
    for(U32 j=1;j<n;j++) digits[j]=digits[j/10]+j%10;
    U32 id=0;
    for(U32 a=1;a<=W;a++){
        if(W%a) continue;
        for(U32 z=0;z<W;z+=a) classify[z]=id;
        id++;
    }
}

API void plain(U32 n, const U8 *digits, const U16 *classify, U32 *out, U32 *bins) {
    /* The small-prime part repeats every PERIOD high blocks. */
    for(U32 r=0;r<PERIOD;r++){
        for(int c=0;c<=45*C+C-1;c++) bins[c]=0;
        U64 offset=(U64)r*L;
        for(U32 j=(9-offset%9)%9;j<L;j+=9){
            U32 g=classify[(offset+j)/9%W];
            bins[digits[j]*C+g]++;
        }
        for(U32 h=r;h<n;h+=PERIOD) {
            for(int s=36;s<=45;s+=9){
                int target=s-digits[h];
                if(target<0) continue;
                U32 *dest=out+(h/4000*2+(s==45))*C;
                for(int j=0;j<C;j++) dest[j]+=bins[target*C+j];
            }
        }
    }
}

API void prime_blocks(U32 m, U32 n, const U8 *digits, const U16 *classify,
                      U32 *out, U32 *tab, U32 *low) {
    for(U32 j=0;j<L;j++) tab[digits[j]*m+j%m+1]++;
    for(U32 j=1;j<=46*m;j++) tab[j]+=tab[j-1];
    for(U32 j=0;j<L;j++) low[tab[digits[j]*m+j%m]++]=j;
    U32 residue=0;
    U32 delta=L%m;
    for(U32 h=0;h<n;h++) {
        int need=36-digits[h];
        U32 *dest=out+(h/4000)*2*C;
        U32 off=(U64)h*L%(9*W);
        for(int a=0;a<2;a++,need+=9,dest+=C){
            if(need<0) continue;
            U32 j=need*m+residue;
            U32 beg=(j==0) ? 0 : tab[j-1];
            for(U32 i=beg;i<tab[j];i++){
                U32 z=(off+low[i])/9;
                if(z>=W) z-=W;
                dest[classify[z]]++;
            }
        }
        residue=residue>=delta ? residue-delta : residue+(m-delta);
    }
}

API U64 triples(U32 m, U32 n, const U8 *digits, U32 *table) {
    U64 ret=0;
    if(m>75000){
        for(U64 x=0;x<(U64)n*L;x+=m)
            if(digits[x/L]+digits[x%L]==36) ++ret;
        return ret;
    }
    for(U32 j=0;j<L;j++) if(digits[j]<=36) table[(j%m)*37+digits[j]]++;
    for(U32 h=0;h<n;h++){
        if(digits[h]>36) continue;
        U32 key=(m-(U64)h*L%m)%m;
        ret+=table[key*37+(36-digits[h])];
    }
    return ret;
}

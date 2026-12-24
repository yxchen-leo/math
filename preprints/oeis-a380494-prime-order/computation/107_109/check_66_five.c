/* Independent five-decimal-place check. Class indices are numerical gcds
   ranked in increasing order, with no special case for 11. */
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
enum {L=100000,W=862400,C=126,PERIOD=1078,B=4000};
static const int sums[4]={65,32,35,60};
static const int weights[3]={1000,400,60};

API void prepare_five(U32 length,U8 *digits,U8 *group){
    for(U32 n=1;n<length;n++) digits[n]=digits[n/10]+n%10;
    U32 idx=0;
    for(U32 t=1;t<=W;t++) if(W%t==0){
        for(U32 x=0;x<W;x+=t) group[x]=idx;
        idx++;
    }
}

API void plain_five(U32 length,const U8 *digits,const U8 *group,U32 *table,U32 *out){
    for(U32 r=0;r<PERIOD;r++){
        for(int i=0;i<46*C;i++) table[i]=0;
        for(U32 j=0;j<L;j++)
            table[digits[j]*C+group[(r*L+j)%W]]++;
        for(U32 h=r;h<length;h+=PERIOD){
            for(int k=0;k<4;k++){
                int s=sums[k]-digits[h];
                if(s<0 || s>45) continue;
                U32 *dst=out+(h/B*4+k)*C;
                for(int g=0;g<C;g++) dst[g]+=table[s*C+g];
            }
        }
    }
}

API void progression_five(U32 m,U32 length,const U8 *digits,const U8 *group,
                          U32 *table,U32 *tail,U32 *out){
    for(U32 j=0;j<L;j++) table[digits[j]*m+j%m+1]++;
    for(U32 j=1;j<=46*m;j++) table[j]+=table[j-1];
    for(U32 j=0;j<L;j++) tail[table[digits[j]*m+j%m]++]=j;
    U32 offset=0, residue=0, stride=L%m;
    for(U32 h=0;h<length;h++){
        for(int k=0;k<4;k++){
            int s=sums[k]-digits[h];
            if(s<0 || s>45) continue;
            U32 *dst=out+(h/B*4+k)*C;
            U32 block=s*m+residue;
            U32 start=block ? table[block-1] : 0;
            for(U32 j=start;j<table[block];j++){
                U32 x=offset+tail[j];
                dst[group[x<W ? x : x-W]]++;
            }
        }
        offset+=L;
        if(offset>=W) offset-=W;
        residue=residue>=stride ? residue-stride : residue+m-stride;
    }
}

API U64 triples_five(U32 m,U32 n,const U8 *digits,U32 *table){
    U64 ans=0;
    if(m>=55000){
        for(U64 x=m;x<(U64)n*L;x+=m){
            int s=digits[x/L]+digits[x%L];
            if(s==65) ans+=1000;
            if(s==32) ans+=400;
            if(s==35) ans+=60;
        }
        return ans;
    }
    for(U32 j=0;j<L;j++) table[(j%m)*46+digits[j]]++;
    U32 residue=0,stride=L%m;
    for(U32 h=0;h<n;h++){
        const U32 *row=table+residue*46;
        for(int k=0;k<3;k++){
            int s=sums[k]-digits[h];
            if(s>=0 && s<=45) ans+=(U64)weights[k]*row[s];
        }
        residue=residue>=stride ? residue-stride : residue+m-stride;
    }
    return ans;
}

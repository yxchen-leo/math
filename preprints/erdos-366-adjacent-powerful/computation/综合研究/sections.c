/* Independent recount of every box. Does not include hybrid.c.
   No primality test is used. A number is marked if ANY square >1 divides it.
   The largest legal a for each b is determined by integer bisection using
   monotonicity in b. Supports the documented ranges with hi <= 10^36. */
#ifdef _WIN32
#define EX __declspec(dllexport)
#else
#define EX __attribute__((visibility("default")))
#endif
typedef __uint128_t W;
typedef __UINT64_TYPE__ L;
typedef __UINT32_TYPE__ I;
typedef __UINT8_TYPE__ Byte;
extern void *calloc(__SIZE_TYPE__,__SIZE_TYPE__);
static Byte *skip;
static I cap;

EX int init_sections(I n){
    if(!n || n>1000000000u || skip) return 0;
    cap=n;
    skip=calloc(n+1,1);
    if(!skip) return 0;
    for(L j=2;j*j<=n;++j)
        for(L k=j*j;k<=n;k+=j*j) skip[k]=1;
    return 1;
}
static int coprime(I u,I v){
    if(u==1 || v==1)return 1;
    if(!(u&1) && !(v&1))return 0;
    u>>=__builtin_ctz(u);
    v>>=__builtin_ctz(v);
    while(u!=v && u!=1 && v!=1){
        if(u>v){u-=v;u>>=__builtin_ctz(u);}
        else {v-=u;v>>=__builtin_ctz(v);}
    }
    return (u==1 || v==1);
}
static W cube(L a){return (W)a*a*a;}
static L trunc_root(W v, L prev){
    if(cube(prev)<=v) return prev;
    L low=0;
    while(prev>low+1){
        L m=(prev+low)/2;
        if(cube(m)>v)prev=m;else low=m;
    }
    return low;
}
EX int section(L *range, L *box, L *out){
    W low=((W)range[0]<<64) | range[1];
    W high=((W)range[2]<<64) | range[3];
    L cut=range[4];
    L D1=box[0], D2=box[1], B1=box[2], B2=box[3], A1=box[4], A2=box[5];
    if(!skip || D2>cap || B2>cap || !A1 || !B1 || !D1 || A2>((L)1<<40) ||
       D1>D2 || B1>B2 || A1>A2 || low>=high)return 0;
    for(L d=D1; d<=D2; ++d){
        if(skip[d])continue;
        W d5=(W)d*d*d*d*d;
        W h=high/d5,l=low/d5;
        L top=A2, bot=A2;
        for(L b=B1;b<=B2;++b){
            if(skip[b])continue;
            W b4=(W)b*b*b*b;
            if(b4>h)break;
            if(!coprime((I)d,(I)b))continue;
            top=trunc_root(h/b4,top);
            if(top<A1)break;
            bot=l?trunc_root(l/b4,bot):0;
            L pos=bot<A1?A1:bot+1;
            if(pos>top)continue;
            L c=top-pos+1;
            out[0]+=c;
            out[1]++;
            out[2]+=b;
            out[3]+=d;
            out[4]+=pos;
            out[5]+=top;
            out[6]+=c>=cut?c:0;
        }
    }
    return 1;
}


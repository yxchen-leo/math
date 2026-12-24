/* Exact pre-search for the integer left pivot.  No result of this routine
   is used as a proof.  r[j] is R+j or its residue modulo an odd modulus
   large enough for the application.  Caller supplies arrays of length
   12*(H+7) words and 12*(H+7) bytes, initially zero. */
#if defined(_WIN32)
# define API __declspec(dllexport)
#else
# define API
#endif
typedef unsigned int u32;
typedef unsigned long long u64;
static inline u32 gcd(u32 a,u32 b){
  while(b){u32 t=a%b; a=b;b=t;}
  return a;
}
static inline u32 ord(u32 a){return a&-a;}
static inline void put(unsigned y,unsigned bits,unsigned upper,
                       u32 *list,u32 *count,unsigned char *mask){
    if(!y||y>=upper)return;
    if(!mask[y])list[(*count)++]=y;
    mask[y]|=bits;
}
/* The ordinate y is positive. Mask bits 1 and 2 encode input parity 0 or 1.
   On output the table is indexed by y at the lower endpoint, or all zero. */
API int pivot(u32 *r,u32 t,u32 H,u32 bottom,
              u32 *buffer,unsigned char *tags,u64 *work,u32 *depth){
    if(H<bottom||H>10000000)return -1;
    u32 cap=6*(H+7),n=cap-1;
    u32 *s=buffer, *q=buffer+cap;
    unsigned char *u=tags,*v=tags+cap;
    for(u32 y=1;y<cap;++y){s[y-1]=y;u[y]=3;v[y]=0;}
    *work=0; *depth=0;
    for(u32 j=H;j>bottom && n;--j){
        u32 upper=6*(j+6), h=ord(t+j),m=0;
        u32 clock=r[j];
        if(clock)clock/=ord(clock);
        *work+=n; *depth+=1;
        for(u32 l=0;l<n;++l){
            u32 y=s[l],p=u[y]; u[y]=0;
            u32 g=clock?gcd(y,clock):y/ord(y);
            u32 z=y/g;
            u32 b=(h==1?p:p&2);
            if(b){
                if(g==1){if(!(j&1))b=((b&1)<<1)|(b>>1);put(y+j,b,upper,q,&m,v);}
                else put(z,b,upper,q,&m,v);
            }
            if(h>1 && (p&1)){
                u32 e=ord(y),end=e<h?e:h;
                for(u32 d=2;d<=end;d*=2) put(z/d,d==h?3:2,upper,q,&m,v);
            }
        }
        u32 *tmp=s;s=q;q=tmp;
        unsigned char *w=u;u=v;v=w;
        n=m;
    }
    if(u!=tags)for(u32 l=0;l<n;++l){tags[s[l]]=u[s[l]];u[s[l]]=0;}
    return n;
}

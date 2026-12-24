/* Rotate the sieving variable for short slices. See 筛法与核验.md.
   API compatible with hybrid.c for initialization and validation. */
#include "hybrid.c"

static Root powers[2][MAXPR];
static U *present;
static int configured;

EX int prepare_axes(void){
    CHECK(ready && !configured);
    /* This bitmap is a negative filter. Exact tests keep all collisions. */
    present=calloc(1u<<22,sizeof(U));
    CHECK(present);
    for(I j=0;j<offsets[TAB];++j){
        I s=pool[j].full;
        present[s>>6]|=(U)1<<(s&63);
    }
    for(I i=0;i<countP;i++){
        I p=roots[i].p;
        S *inv=calloc(p,sizeof(S));
        CHECK(inv);
        inv[1]=1;
        for(I t=2;t<p;t++)inv[t]=(S)(p-(p/t)*inv[p%t]%p);
        for(I e=4;e<=5;e++){
            Root *r=powers[e-4]+i;
            r->p=p; r->pp=p*p;
            if(e%p){
                r->inv3=inv[e%p];
                CHECK(e*r->inv3%p==1);
            }
            r->head=calloc(p,sizeof(S)); r->prev=calloc(p,sizeof(S));
            CHECK(r->head && r->prev);
            for(I t=1;t<p;t++){
                I u=inv[t];
                CHECK(u*t%p==1);
                I k=u*u%p;
                k=k*k%p;
                if(e==5)k=k*u%p;
                r->prev[t]=r->head[k];
                r->head[k]=(S)t;
            }
        }
        free(inv);
    }
    configured=1;
    return 1;
}

static int lines(I e,Z k,U first,I plus,Event *ev){
    if(e==3)return progressions(k,first,plus,ev);
    I n=0;
    for(I i=0;i<countP;i++){
        Root r=powers[e-4][i];
        I p=r.p,pp=r.pp;
        I v=(I)(k%pp);
        if(plus && v)v=pp-v;
        for(I t=r.head[v%p];t;t=r.prev[t]){
            U c=(U)t*t;
            c=c*c%pp;
            if(e==5)c=c*t%pp;
            I u=(I)(c*v%pp);
            CHECK(u%p==1 && n<3*MAXPR);
            I off=(I)((t+p-first%p)%p);
            I off2=0,step2=0;
            if(e%p){
                I z=(u-1)/p;
                I a=(p-z)*t%p*r.inv3%p;
                I h=t+p*a;
                U w=(U)h*h%pp;
                w=w*w%pp;
                if(e==5)w=w*h%pp;
                CHECK(w*v%pp==1);
                step2=pp;
                off2=(I)(((U)h+pp-first%pp)%pp);
            }else if(u==1){
                step2=p;
                off2=off;
            }
            ev[n++]=(Event){off,p,off2,step2,i+1};
        }
    }
    return (int)n;
}

/* Same exact tests as rough, with a bitmap and the same non-unit check. */
static inline int probe(Z x,U *o){
    I ch=signature(x);
    if(ch&NONUNIT)return -__LINE__;
    I sig=ch&KCHAR;
    if(!sig && sq(root2(x))==x){o[5]++;return 1;}
    if(!(ch&CFAIL) && cb(root3(x))==x){o[6]++;return 1;}
    if(!((present[sig>>6]>>(sig&63))&1))return 0;
    I j=sig&KMASK;
    I end=offsets[j+1];
    int saw=0;
    for(I i=offsets[j];i<end;++i) if(pool[i].full==sig){
        saw=1;
        I p=pool[i].p;
        o[7]++;
        if(x%p==0 && x%cb(p)==0){
            Z y=x/cb(p);
            if(sq(root2(y))==y){o[8]++;return 1;}
        }
    }
    CHECK(saw);
    return 0;
}

EX int check_axes(U h,U l,U *o){
    Z x=zi(h,l);
    CHECK(configured && x && x<=limM+1);
    Z r=strip(x,countP);
    o[10]=(U)r;o[11]=(U)(r>>64);
    return r?probe(r,o):0;
}

static inline int examine(Z m,U a,I b,I d,I plus,I last,I bad,I audit,U *o){
    if(m==1 && !plus){o[2]++;return 1;}
    Z n=plus?m+1:m-1;
    Z r=bad?0:strip(n,last);
    if(audit)CHECK(strip_reference(n)==r);
    if(!r)return 1;
    o[3]++;o[4]+=(U)r;o[9]+=(U)(r>>64);
    int q=probe(r,o);
    if(q<0)return q;
    if(audit){
        U z[16]={0};
        CHECK(rough(r,z)==q);
    }
    if(q){
        U hits=o[15]++;
        CHECK(hits<MAXHITS);
        U *v=o+16+5*hits;
        v[0]=a;v[1]=b;v[2]=d;v[3]=(U)m;v[4]=(U)(m>>64);
    }
    return 1;
}

/* A row is (e,u,v,l,r).
     e=3 : (a,b,d)=(t,u,v), t>=u, t>=v
     e=4 : (a,b,d)=(u,t,v), t> u, t>=v
     e=5 : (a,b,d)=(u,v,t), t> u, t> v.
   All three rows assume l<=t<=r. Only b and d need be squarefree.
   The sums for a,b,d,ab count only candidates in the domain.
   The line counter includes empty lines after the coprimality sieve. */
static inline int run_axis(Block *t,I e,I u,I v,U l,U r,Z lo,Z hi,
        I plus,I cut,I audit,U *o){
    CHECK(3<=e && e<=5 && l && l<=r && u && v);
    CHECK(l>=u+(e>=4) && l>=v+(e==5));
    CHECK(u<=largestB && v<=largestB && r<=(e==3?root3(hi):e==4?largestB:largestD));
    if(nonsqfree[v] || (e==3 && (nonsqfree[u] || gcd32(u,v)!=1)))return 1;
    Z k1=e==3?fourth(u):cb(u);
    Z k2=e==5?fourth(v):fifth(v);
    CHECK(k1<=hi/k2);
    Z k=k1*k2;
    CHECK((e==3?cb(l):e==4?fourth(l):fifth(l))>lo/k);
    CHECK((e==3?cb(r):e==4?fourth(r):fifth(r))<=hi/k);
    int sieved=r-l+1>=cut;
    int ev=0;
    if(sieved){
        ev=lines(e,k,l,plus,t->ev);
        if(ev<0)return ev;
    }
    o[1]++;
    if(e==3){
        U cnt=r-l+1,sa=(U)(((Z)r+l)*cnt/2);
        o[0]+=cnt;o[10]+=sa;o[11]+=cnt*u;o[12]+=cnt*v;o[13]+=sa*u;
        if(sieved)o[14]+=cnt;
    }
    /* Primes dividing v are the only coprimality exclusions for t.
       Mark multiples within each block in a separate array. */
    I fac[12],nf=0;
    if(e!=3 && v>1){
        I rem=v;
        for(I i=0;i<countP && roots[i].pp<=rem;++i){
            I p=roots[i].p;
            if(rem%p==0){
                CHECK(nf<12);
                fac[nf++]=p;
                rem/=p;
                CHECK(rem%p);
            }
        }
        if(rem>1){
            CHECK(nf<12);
            fac[nf++]=rem;
        }
    }
    B skip[SEG];
    for(U base=l;base<=r;base+=SEG){
        I len=r+1-base>=SEG?SEG:(I)(r+1-base);
        if(sieved)sieve(t,(I)ev,len);
        if(e!=3){
            __builtin_memcpy(skip,nonsqfree+base,len);
            for(I j=0;j<nf;++j){
                I p=fac[j];
                I q=(I)((p-base%p)%p);
                for(;q<len;q+=p)skip[q]=1;
            }
        }
        for(I j=0;j<len;j++){
            U z=base+j;
            if(e!=3){
                if(audit)CHECK((skip[j]!=0)==(nonsqfree[z] || gcd32((I)z,v)!=1));
                if(skip[j])continue;
                U b=e==4?z:v,d=e==4?v:z;
                o[0]++;o[10]+=u;o[11]+=b;o[12]+=d;o[13]+=u*b;
                if(sieved)o[14]++;
            }
            I bad=sieved?t->bad[j]:0;
            if(bad && !audit)continue;
            U a=e==3?z:u;
            I b=e==3?u:e==4?(I)z:v;
            I d=e==5?(I)z:v;
            Z m=k*(e==3?cb(z):e==4?fourth(z):fifth(z));
            if(audit)CHECK(cb(a)*fourth(b)*fifth(d)==m && lo<m && m<=hi);
            int ok=examine(m,a,b,d,plus,sieved?t->last[j]:countP,bad,audit,o);
            if(ok<0)return ok;
        }
    }
    return 1;
}

EX int axes_scan(U lh,U ll,U hh,U hl,U *rows,U count,I plus,I cut,I audit,U *o){
    Z lo=zi(lh,ll),hi=zi(hh,hl);
    CHECK(configured && lo<hi && hi<=limM && plus<=1 && count);
    Block *t=calloc(1,sizeof(Block));
    CHECK(t);
    for(U j=0;j<count;j++,rows+=5){
        if(rows[0]>5 || rows[1]>largestB || rows[2]>largestB){free(t);return -__LINE__;}
        int ok=run_axis(t,(I)rows[0],(I)rows[1],(I)rows[2],rows[3],rows[4],
                        lo,hi,plus,cut,audit,o);
        if(ok<0){free(t);return ok;}
    }
    free(t);
    return 1;
}

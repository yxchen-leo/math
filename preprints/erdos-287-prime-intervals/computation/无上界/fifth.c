/* Lower sieve. Extra savings from two further Buchstab expansions.
   t,u,v have grid 1/m; z,x have grid 1/Q. See proof for domain.
   Exponent endpoints measured in units of 1/G. */
#include "linear.h"
#define J 5040
static int minimum(int a,int b){return a<b?a:b;}
static int maximum(int a,int b){return a>b?a:b;}
static int m,G,T,Q;
static int tent(int a,int b){return minimum((G+a)/2,G-(3*b+1)/2);}
typedef struct{int a,b,z;} choice;
/* [a,b] contains the sum of selected entries.
   z is an upper bound on the W cost of the skipped entries. */
static choice r[8];
static int baseline(int t,int u,int v,int *dhi){
    int lo=T,hi=T,P=t+u+v;
    int seq[3]={t,u,v};
    for(int i=0;i<8;i++){
        int a=0,b=0,z=0,l=0,y=0,yy=0;
        for(int j=0;j<3;j++){
            int w=seq[j];
            if((i>>j)&1){a+=w; b+=w+J;}
            else {
                z=maximum(z,yy+2*(w+J));
                l=maximum(l,y+2*w);
                y+=w;
                yy+=w+J;
            }
        }
        r[i]=(choice){a,b,z};
        int d,e;
        if((i&(i-1))==0){
            int s=(8*G+3*a)/14,h=(8*G+3*b)/14;
            d=maximum(minimum((2*G+P-3*b)/3,maximum(s,(5*G+P)/9)),
                      minimum((2*G-3*b-3*(v+J))/2,s));
            e=maximum(minimum((2*G+P+3*J-3*a)/3,maximum(h,(5*G+P+3*J)/9)),
                      minimum((2*G-3*a-3*v)/2,h));
        }else{
            d=tent(a,b);
            e=tent(b,a);
        }
        lo=maximum(lo,minimum(G-z,d));
        hi=maximum(hi,minimum(G-l,e));
    }
    if(t>=G/5){
        lo=tent(t,t+J);
        hi=tent(t+J,t);
    }
    *dhi=minimum(hi,5*G/8);
    return lo;
}
static Z inner(int t,int u,int v,int d,int e){
    int P=t+u+v,A=d-P-3*J,B=e-P;
    if(A<=0 || e>=5*G/8)return 0;
    int start=maximum(2*Q,(int)ceil_pos((Z)B*Q,v)-Q);
    Z ans=0;
    for(int z=start;z<6*Q;z++){
        int w=(int)((Z)A*Q/(Q+z+1));
        int W=(int)ceil_pos((Z)B*Q,Q+z);
        int y0=(int)((Z)A*z/((Q+z)*6));
        choice candidates[16];
        int best=e,len=0;
        for(int j=0;j<8;j++){
            int a=r[j].a,b=r[j].b,c=G-r[j].z;
            if(c<=best)continue;
            int h=minimum(c,G-(P+3*J-b+2*W));
            best=maximum(best,minimum(h,tent(a,b)));
            best=maximum(best,minimum(c,tent(a+w,b+W)));
            if(h>best && tent(a+W,b+y0)>best)
                candidates[len++]=(choice){a,b,h};
            if(c>best && tent(a+w+W,b+W+y0)>best)
                candidates[len++]=(choice){a+w,b+W,c};
        }
        int growCap=G-maximum(r[1].z,u+v+2*J+2*W);
        if(best==e && !len && growCap<=e)continue;
        Z sub=0;
        for(int i=z-Q;i<5*Q;i++){
           int y=(int)((Z)A*z*Q/((Q+z)*(Q+i+1)));
           int Y=minimum(W,(int)ceil_pos((Z)B*(z+1)*Q,(Q+z+1)*(Q+i)));
           int b=best;
           for(int j=0;j<len;j++){
               choice g=candidates[j];
               b=maximum(b,minimum(g.z,tent(g.a+y,g.b+Y)));
           }
           if(growCap>b){
               int cap=minimum(growCap,G-(u+v+2*J+W+2*Y));
               int s=(8*G+3*t)/14;
               int L=maximum(minimum((2*G+P+w+y-3*(t+J))/3,
                                     maximum(s,(5*G+P+w+y)/9)),
                             minimum((2*G-3*(t+J)-3*Y)/2,maximum(s,(5*G-3*Y)/8)));
               b=maximum(b,minimum(cap,L));
           }
           if(b<=e)continue;
           Z f=delta_F(ceil_pos((Z)(i+1)*H,Q),(Z)(b-e)*H/Y);
           sub+=i==z-Q ? f/2 : f;
        }
        ans+=sub/(z+1);
    }
    /* SCALE times the integral in z,x, including the factor 1/(d-P). */
    return (ans/B)*G/Q;
}
int main(int argc,char **argv){
    CHECK(argc==3);
    m=atoi(argv[1]);Q=atoi(argv[2]);
    CHECK(m>=300 && m<=6000 && m%300==0 && Q>=4 && Q<=120);
    G=m*J; T=3*G/5;
    fill();
    Z total=0,small=0,mid=0,big=0,cells=0;
    for(int i=9*m/100;i<24*m/100;i++){
        int t=i*J;
        int base=t<G/5?T:tent(t,t+J);
        for(int j=6*m/100;j<i && j<15*m/100;j++){
            int u=j*J;
            if(t>=G/5 && t+J+3*(u+J)>base)continue;
            if(t<G/5 && t+J+3*(u+J)>(Z)604*G/1000)continue;
            for(int k=(base-t-u-2*J)/(8*J);k<j;k++){
                int v=k*J,e;
                if(t<G/5 && u+v+2*J>4*G/15)continue;
                if(t<G/5 && 19*(base-t-u-2*J)<39*(v+J))continue;
                int d=baseline(t,u,v,&e);
                CHECK(d<=e && d>=base);
                Z x=inner(t,u,v,d,e)/((Z)(i+1)*(j+1)*(k+1));
                total+=x;
                if(t>=G/5)big+=x;
                else if(u>=2*G/15)mid+=x;
                else small+=x;
                cells+=1;
            }
        }
    }
    printf("grid %d size %d cells %lld lower %lld pieces %lld %lld %lld denominator %lld\n",
           m,Q,cells,total,small,mid,big,SCALE);
    return 0;
}

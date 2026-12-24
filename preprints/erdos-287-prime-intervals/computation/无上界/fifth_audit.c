/* Independent fourth and fifth divisor integration. Use ordinary
   rectangular coordinates for all five primes and right sums for
   -F0'. Supply -DGRID=... and optionally -DSUB=... at compilation. */
#define main original_audit
#include "extend_audit.c"
#undef main
#ifndef SUB
#define SUB 1
#endif
#define DI (UN / SUB)
#define M2 (GRID * SUB)
typedef struct {I l,h,c;} Block;
static I fixed(I a,I b,I c){
    return mid(c,mid((ONE+a)/2,(2*ONE-3*b)/2));
}
static I yz(I t,I u,I v){
    I L[4]={t,u,v,0},Hh[4]={t+UN,u+UN,v+UN,0};
    I dlo,dhi;
    if(t>=ONE/5){
        dlo=(ONE+t)/2;
        dhi=(ONE+t+UN)/2;
    }else{
        dlo=top(T,choice(3,L,Hh));
        dhi=mid(5*ONE/8,top(T,choice(3,Hh,L)));
    }
    REQ(dhi>=dlo);
    I A=dlo-t-u-v-3*UN,B=dhi-t-u-v;
    I high=mid(v/DI,A/(3*DI));
    I result=0;
    if(dhi==5*ONE/8)return 0;
    for(I k=B/(7*DI);k<high;k++){
        I w=k*DI;
        L[3]=w;Hh[3]=w+DI;
        I ignored=0,omit=0,level=0;
        Block p[16];int n=0;
        for(int m=0;m<16;m++){
           I c=ONE,a=0,b=0,tot=0;
           for(int h=0;h<4;h++){
              if(m&(1<<h)){a+=L[h];b+=Hh[h];}
              else {c=mid(c,ONE-tot-2*Hh[h]);tot+=Hh[h];}
           }
           if(m==1){ignored=tot;omit=c;}
           if(c<=dhi)continue;
           level=top(level,fixed(a,b,c));
           if(a+w>2*dhi-ONE && 3*(b+DI)<2*(ONE-dhi))p[n++]=(Block){a,b,c};
        }
        if(omit<=dhi && level<=dhi && n==0)continue;
        I accum=0;
        for(I j=up(B-w,6*DI);j<k;j++){
            I y=j*DI,Y=y+DI;
            I d=level;
            for(int z=0;z<n;z++){
                d=top(d,fixed(p[z].l+y,p[z].h+Y,p[z].c));
            }
            if(omit>top(d,dhi)){
                I b=t+UN,s=t+u+v+w+y;
                I mid1=(8*ONE+3*t)/14;
                I low1=mid((2*ONE+s-3*b)/3,top(mid1,(5*ONE+s)/9));
                I low2=mid((2*ONE-3*b-3*Y)/2,top(mid1,(5*ONE-3*Y)/8));
                I cap=mid(omit,ONE-ignored-2*Y);
                d=top(d,mid(cap,top(low1,low2)));
            }
            if(d<=dhi)continue;
            I x=up(Q*(B-w-y),y);
            I z=mid(5*Q,x+Q*(d-dhi)/Y);
            REQ(Q<=x && x<=z);
            accum+=(sum[z]-sum[x])*M2/((j+1)*(j+1));
        }
        result+=accum/(k+1);
    }
    return result;
}
int main(void){
    REQ(GRID%300==0 && GRID>=300 && GRID<=4500 && UN%SUB==0 && SUB<=6);
    make_table();
    I total=0,above=0,side=0;
    for(I i=9*GRID/100;i<24*GRID/100;i++){
       I t=i*UN;
       for(I j=6*GRID/100;j<i && j<15*GRID/100;j++){
           I u=j*UN,b=(ONE+t)/2;
           if(t<ONE/5){
               if(t+3*u+4*UN>604*ONE/1000)continue;
               b=T;
           }else if(t+3*u+4*UN>b)continue;
           for(I k=1;k<j;k++){
               I v=k*UN;
               if(b>t+u+8*v+10*UN)continue;
               if(t<ONE/5){
                   if(u+v+2*UN>4*ONE/15)continue;
                   if(39*(v+UN)>19*(b-t-u-2*UN))continue;
               }
               I z=yz(t,u,v)/((i+1)*(j+1)*(k+1));
               total+=z;
               if(t>=ONE/5)above+=z;
               else if(u>=2*ONE/15)side+=z;
           }
       }
    }
    printf("grid %d sub %d lower %lld side %lld above %lld denominator %lld\n",
       GRID,SUB,total,side,above,S);
    return 0;
}

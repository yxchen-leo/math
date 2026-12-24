#define main generator_main
#include "cusp.c"
#undef main
int main(int argc,char**argv){
    int u=atoi(argv[1]),lo=atoi(argv[2]),hi=atoi(argv[3]),ph=atoi(argv[4]),maxw=atoi(argv[5]);
    if(u<=0 || !(u&1)||lo<0||hi>500000000||ph<1||maxw>MAXH||maxw<8)return 2;
    setup(u);
    int hs[]={24,40,56,80,116,160,224,256};
    int data[2][10]={0};
    for(int r=lo;r<=hi;r++){
        begin(r,maxw);
        if(u==1){U=1;R=r;}else U=u;for(int t=-maxw;t<maxw;++t){
            int f=u==1?mag(r-t)/low(r-t):gcd(u,mag(r-t));for(int y=1;y<=6*(maxw+7);++y)GCD0[t+MAXH][y]=gcd(y,f);
        }
        int good=0,hc=8;
        for(int k=0;k<8;k++){
            int H=hs[k]<maxw?hs[k]:maxw;
            for(int z=0;z<ph;z++){
                int a=2*z+1-(r&1);
                ++turn;J=H;
                for(int t=-H;t<J;t++)lowtwo[t+MAXH]=low(t-a);
                good=1;
                for(int y=-1;y>-6*(H+7)&&good;--y)for(int p=0;p<2;p++)if(survives(-H,y,p)){good=0;break;}
                if(good){hc=k;break;}
            }
            if(good||H==maxw)break;
        }
        data[r&1][hc]++;
    }
    printf("U=%d, N=%d ph=%d maxH=%d\n",u,hi-lo+1,ph,maxw);
    for(int p=0;p<2;p++){
        printf("parity %d",p);
        for(int k=0;k<9;k++)printf(" %d",data[p][k]);
        printf("\n");
    }
    return 0;
}


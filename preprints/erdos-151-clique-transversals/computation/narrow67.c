#include "ram67.c"
static int degcost(int t){
    if(t>=14)return (t-13)*8+3;
    if(t==13)return 4;
    if(t==12)return -2;
    return 3*(t-12)-2;
}
static int order_cost(int i){return i==13?0:i<13?13-i:3*(i-13);}
static int weighted(void){
    int s=0;
    for(int i=0;i<N;i++)s+=order_cost(pop(G[i]));
    return s;
}
static int levels[N][N];
static int random_switch(int w,int noise,int tau,int degreepen,int tabu,int reg){
    int score=-2000000000,i0=-1,j0=-1;
    int price[N];
    for(int i=0;i<N;i++)price[i]=degcost(pop(G[i]));
    // Adapt accepted moves to the local distribution of costs.
    if(!nt || (nt<5 && nind && (int)(xrand()%100)<tau)){
        int favor=-1;
        if(xrand()%100<35){
            int h=0;
            for(int j=0;j<N;j++){
                int p=0;
                for(int i=0;i<N;i++)p+=pairs[i][j];
                int t=p*(xrand()%1024);
                if(t>h)h=t,favor=j;
            }
        }
        for(int i=1;i<N;i++)for(int j=0;j<i;j++){
            int c=pairs[i][j];
            if(!c || (favor>=0 && i!=favor && j!=favor))continue;
            int tr=pop(G[i]&G[j]);
            int s=c*4-tr*w-((price[i]+price[j])*degreepen);
            if(tab[i][j]>itnum)s-=reg*(tab[i][j]-itnum);
            s-=levels[i][j]*reg/20;
            s+=jig(noise);
            if(s>score)i0=i,j0=j,score=s;
        }
        if(i0<0)return 0;
        if(add(i0,j0)<0)return -1;
    }else{
        int t=xrand()%nt;
        int e[3]={-1,-1,-1};
        for(int i=0;i<N && e[0]<0;i++){
            set y=G[i]&(bit(i)-1);
            while(y){
                int j=low(y);y&=y-1;
                set z=G[i]&G[j]&(bit(j)-1);
                int b=pop(z);
                if(t<b){
                    while(t-->0)z&=z-1;
                    e[0]=i;e[1]=j;e[2]=low(z);break;
                }
                t-=b;
            }
        }
        if(e[0]<0)return -1;
        for(int x=0;x<3;x++){
            int i=e[x==2?0:x],j=e[x==2?2:x+1];
            int a=extra(i,j,0);
            int s=-4*a+pop(G[i]&G[j])*w+degreepen*(degcost(pop(G[i])-1)+degcost(pop(G[j])-1));
            if(tab[i][j]>itnum)s-=reg*(tab[i][j]-itnum);
            s-=levels[i][j]*reg/20;
            s+=jig(noise);
            if(s>score)i0=i,j0=j,score=s;
        }
        if(i0<0)return -1;
        drop(i0,j0);
    }
    tab[i0][j0]=tab[j0][i0]=itnum+1+xrand()%tabu;
    levels[i0][j0]++;
    return 1;
}
EXPORT int walk(int count,int tcost,int noise,int tau,int degreepen,int tabu,int reg){
    for(int i=0;i<N;i++)for(int j=0;j<i;j++)levels[i][j]=0;
    int bcost=best*8+weighted()*degreepen;
    for(int k=0;k<count;k++){
        if(!nt && !nind)return 0;
        itnum++;
        int S=nind/(best>100?100:70);
        if(S<1)S=1;
        if(S>4)S=4;
        if(random_switch(tcost*S,noise*S,tau,degreepen*S,tabu,reg*S)<0)return -1;
        if(nind>5000)break;
        if(!nt && !nind){record();break;}
        if(nt<=besttri){
            int price=nind*8+weighted()*degreepen;
            if(nt<besttri || price<bcost){record();bcost=price;}
        }
    }
    return best+besttri*100000;
}

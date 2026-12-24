/* Use only residues from a specified list. The list may include a few
   suggested phases, numbered 0..255 (a=2*z+1-(r&1)). */
#define CUSTOM_LIFT
#include "cut.c"
extern void *fopen(const char*,const char*);
extern int fscanf(void*,const char*,...);
extern int fclose(void*);
int main(int argc,char **argv){
    if(argc!=8)return 1;
    int u=atoi(argv[1]),ph=atoi(argv[2]),H=atoi(argv[3]),end=atoi(argv[4]),
       many=atoi(argv[5]),target=atoi(argv[6]);
    if(u<=0||!(u&1)||u>100000000||ph<1||ph>128||H>MAXH||H<1||
       end<1||end>MAXH||many<1||many>K)return 2;
    void *f=fopen(argv[7],"r");
    if(!f)return 3;
    setup(u);
    int n=0,r,m;
    double sum[2]={0,0};
    printf("# U=%d choices=%d H=%d J=%d many=%d\n",u,ph,H,end,many);
    while(fscanf(f,"%d %d",&r,&m)==2){
        if(r<0||r>=2*u||m>128||m<0)return 4;
        n++;
        int taken[256]={0},zz[256],l=0;
        for(int i=0;i<m;i++){
            int v;
            if(fscanf(f,"%d",&v)!=1||v<0||v>=256)return 5;
            if(!taken[v]){taken[v]=1;zz[l++]=v;}
        }
        for(int i=0;i<ph;i++)if(!taken[i])zz[l++]=i;
        best=count=0;
        begin(r,H>end?H:end);
        for(int z=0;z<l;z++){
            int a=2*zz[z]+1-(r&1);
            double p=flowsearch(a,H,end);
            if(p>0){record(a,H,end,p);if(p>best)best=p;}
            if(best*1000>=target)break;
        }
        if(count>0)sum[r&1]+=submit(r,many);
        if(!(n%1000)){printf("# progress %d %.10f %.10f\n",n,sum[0],sum[1]);fflush((void*)0);}
    }
    fclose(f);
    printf("# end %d %.10f %.10f\n",n,sum[0],sum[1]);
    return 0;
}

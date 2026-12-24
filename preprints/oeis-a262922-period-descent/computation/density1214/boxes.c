/* Try several distinct boxes over each base residue.
   Each box is complementary to a finite list of prime power constraints.
   Floating point results are used for ranking only. */
#define main single_main
#include "cusp.c"
#undef main
#define LIM 512
#define NC 512
#define K 6
typedef struct {int a,h,j,w,n; double p; int q[LIM],v[LIM];} Box;
static Box boxes[NC];
static int count,ns,chosen[K],used[NC],qbit[M][F],qcnt[M],qprev[M],epoch;
static void record(int a,int H,int end,double p){
    if(nban>LIM||count>=NC||p<0.003)return;
    Box *c=&boxes[count];c->a=a;c->h=H;c->j=end;c->n=nban;c->p=p;c->w=work;
    for(int l=0;l<nban;++l){ c->q[l]=forbP[l]; c->v[l]=forbV[l]; }
    used[count++]=0;
}
static double intersect(int b,int mask){
    ++epoch;
    double p=1;
    for(int z=-1;z<ns;z++){
        if(z>=0 && !(mask>>z&1))continue;
        Box *c=&boxes[z<0 ? b:chosen[z]];
        for(int i=0;i<c->n;i++){
            int q=c->q[i],v=(c->v[i]+MAXH)%powq[q];
            if(v>=F){ // original t is recovered uniquely since each lies in [-MAXH,MAXH)
                v=(c->v[i]+MAXH-powq[q])%powq[q];
            }
            if(qbit[q][v]==epoch)continue;
            qbit[q][v]=epoch;
            if(qprev[q]!=epoch){qprev[q]=epoch;qcnt[q]=q;}
            if(--qcnt[q]<=0)return 0;
            p*=((double)qcnt[q])/(qcnt[q]+1);
        }
    }
    return p;
}
static double gain(int b) {
    double s=boxes[b].p;
    for(int m=1;m<(1<<ns);m++)s+=(__builtin_parity((unsigned)m)?-1:1)*intersect(b,m);
    return s;
}
static double submit(int r,int many) {
    double total=0;
    for(ns=0;ns<many;ns++){
        int best=-1;
        double val=ns==0?0.003:0.006;
        for(int b=0;b<count;++b)if(!used[b]&&boxes[b].p>=val-1e-10){
            double p=gain(b);
            if(p>val+1e-10||(best>=0 && p>=val-1e-10 && boxes[b].w<boxes[best].w)){
                val=p;best=b;
            }
        }
        if(best<0)break;
        chosen[ns]=best;used[best]=1;total+=val;
        Box *c=&boxes[best];
        printf("%d %d %d %d %d %.15f",r,c->a,c->h,c->j,c->w,c->p);
        for(int i=0;i<c->n;i++)printf(" %d:%d",c->q[i],c->v[i]);
        printf("\n");
        if(total>0.995)break;
    }
    return total;
}
#ifndef CUSTOM_SEARCH
int main(int argc,char**argv){
    if(argc<7)return 1;
    int u=atoi(argv[1]),lo=atoi(argv[2]),hi=atoi(argv[3]),ph=atoi(argv[4]),maxw=atoi(argv[5]),many=atoi(argv[6]);
    if(u<=0 || !(u&1) || u>100000000 || lo<0 || hi>=2*u|| ph<1 || ph>128 || maxw>MAXH || maxw<8||many<1||many>K)return 2;
    setup(u);
    double sum[2]={0,0};
    int found=0;
    int hs[]={24,40,56,80,112,144,192,256};
    printf("# U=%d interval=%d-%d choices=%d max=%d many=%d\n",u,lo,hi,ph,maxw,many);
    for(int r=lo;r<=hi;r++){
        best=0; count=0;
        begin(r,maxw);
        for(int k=0;k<8;k++){
            int H=hs[k]<maxw?hs[k]:maxw;
            for(int z=0;z<ph;z++){
                int a=2*z+1-(r&1);
                double p=search(r,a,H,H,0.008);
                if(p>0){record(a,H,H,p); if(p>best)best=p;}
                if(best==1)break;
            }
            if(best==1||H==maxw)break;
        }
        if(count>0){sum[r&1]+=submit(r,many);found++;}
        if(!(r%100)){printf("# progress %d %d %.10f %.10f\n",r,found,sum[0],sum[1]);fflush((void*)0);}
    }
    printf("# end %d %d %.10f %.10f\n",hi,found,sum[0],sum[1]);
    return 0;
}
#endif

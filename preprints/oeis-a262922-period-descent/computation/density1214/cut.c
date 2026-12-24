/* An alternative discovery algorithm: a graph separating possible starts
   from live endpoints, with an infinite capacity on every unremovable edge.
   The cost of a label is 1/q per edge, though verification bans each label
   only once. Greedy and minimum cut candidates may both be retained. */
#define CUSTOM_SEARCH
#include "boxes.c"
#define NMAX 200000
#define EMAX 2000000
#define SOURCE 1
#define SINK 2
#define INF 100000000
static int allocated,edges,bad;
static int ver[F][W][2],node[F][W][2];
static int head[NMAX],to[EMAX],cap[EMAX],nxt[EMAX],labq[EMAX],labt[EMAX];
static int lev[NMAX],queue[NMAX],edge[NMAX];
static inline int newnode(void){
    if(allocated>=NMAX-1){bad=1;return 0;}
    ++allocated;head[allocated]=-1;return allocated;
}
static inline void arc(int u,int v,int q,int t){
    if(edges>EMAX-3){bad=1;return;}
    int e=edges;edges+=2;
    nxt[e]=head[u];to[e]=v;head[u]=e;cap[e]=q?1000000/q:INF;
    labq[e]=q;labt[e]=t;
    nxt[e+1]=head[v];to[e+1]=u;head[v]=e+1;cap[e+1]=0;
}
static int bfs(void){
    for(int v=1;v<=allocated;v++){lev[v]=-1;edge[v]=head[v];}
    int h=0,k=0;
    lev[SOURCE]=0;queue[k++]=SOURCE;
    while(h<k){
        int u=queue[h++];
        for(int e=head[u];e>=0;e=nxt[e]){
            if(!cap[e]||lev[to[e]]!=-1)continue;
            int v=to[e];lev[v]=lev[u]+1;queue[k++]=v;
        }
    }
    return lev[SINK]!=-1;
}
static int send(int u,int amount){
    if(u==SINK)return amount;
    int remaining=amount;
    for(int e=edge[u];e>=0;e=edge[u]=nxt[e]){
        int v=to[e];
        if(!cap[e]||lev[v]!=lev[u]+1)continue;
        int f=send(v,cap[e]<remaining?cap[e]:remaining);
        cap[e]-=f;cap[e^1]+=f;remaining-=f;
        if(!remaining)break;
    }
    return amount-remaining;
}
/* The compulsory move uses gcd(y, r-t, U). If it can lead to a default
   survivor, the node must belong to the sink side of any valid cut. */
static int build(int t,int y,int p){
    if(bad)return 0;
    if(survives(t,y,p))return SINK;
    int b=t+MAXH,k=y+M;
    if(ver[b][k][p]==turn)return node[b][k][p];
    ver[b][k][p]=turn;work++;
    int ans=0,m=gcdU(t,y),c=mag(y)/m;
    for(int j=0;j<dc[c];j++){
        int l=divs[c][j];
        if(l>1 && gcd(l,U/m)!=1)continue;
        struct Move v;
        children(&v,t,y,p,l*m);
        int child[16],n=0;
        for(int i=0;i<v.n;i++){
            int z=build(t+1,v.y[i],v.p[i]);
            if(z==SINK){child[0]=z;n=1;break;}
            if(z)child[n++]=z;
        }
        if(!n)continue;
        if(!ans)ans=newnode();
        if(l>1 && n>1){
            int extra=newnode();
            arc(ans,extra,largest[l],t);
            for(int i=0;i<n;i++)arc(extra,child[i],0,t);
        } else {
            for(int i=0;i<n;i++)arc(ans,child[i],largest[l],t);
        }
    }
    return node[b][k][p]=ans;
}
static double flowsearch(int a,int H,int end){
    ++turn;J=end;work=nban=0;allocated=edges=bad=0;
    newnode();newnode();
    for(int t=-H;t<J;t++)lowtwo[t+MAXH]=low(t-a);
    for(int y=-1;y>-6*(H+7);--y)for(int p=0;p<2;p++)if(survives(-H,y,p))return -1;
    for(int y=-1;y>-6*(H+7);--y)for(int p=0;p<2;p++){
        int v=build(-H,y,p);
        if(v)arc(SOURCE,v,0,-H);
    }
    if(bad)return -1;
    int flow=0;
    while(bfs()){
        int val=send(SOURCE,INF);
        if(!val||(flow+=val)>=INF)return -1;
    }
    double score=1;
    for(int e=0;e<edges;e+=2)if(lev[to[e+1]]>=0 && lev[to[e]]<0){
        int q=labq[e],t=labt[e];
        if(!q||nban==MAXBANS)return -1;
        int r=(t+MAXH)%qstep[q];
        if(banned[q][r]==turn)continue;
        if(nb[q]!=turn){nb[q]=turn;bancount[q]=0;}
        banned[q][r]=turn;
        int left=q-bancount[q]++;
        if(left==1)return -1;
        score*=((double)left-1)/left;
        forbP[nban]=q;forbV[nban++]=mod(t,powq[q]);
    }
    return score;
}
#ifndef CUSTOM_LIFT
int main(int argc,char**argv){
    if(argc!=9)return 1;
    int u=atoi(argv[1]),lo=atoi(argv[2]),hi=atoi(argv[3]),ph=atoi(argv[4]),H=atoi(argv[5]),
        end=atoi(argv[6]),many=atoi(argv[7]),extra=atoi(argv[8]);
    if(u<=0||!(u&1)||u>100000000||lo<0||hi>=2*u||ph<1||ph>128||H>MAXH||H<1||
       end<1||end>MAXH||many<1||many>K)return 2;
    setup(u);
    double sum[2]={0,0};
    int found=0;
    int hs[]={24,40,56,80,112,144,192,256};
    printf("# U=%d interval=%d-%d choices=%d H=%d J=%d many=%d\n",u,lo,hi,ph,H,end,many);
    for(int r=lo;r<=hi;r++){
        best=count=0;
        begin(r,H>end?H:end);
        for(int z=0;z<ph;z++){
            int a=2*z+1-(r&1);
            double p=flowsearch(a,H,end);
            if(p>0){record(a,H,end,p);if(p>best)best=p;}
            if(best==1)break;
        }
        if(extra && best<1){
            for(int k=0;k<8;k++){
                int h=hs[k]<H?hs[k]:H;
                for(int z=0;z<ph;z++){
                    int a=2*z+1-(r&1);
                    double p=search(r,a,h,h,0.008);
                    if(p>0){record(a,h,h,p); if(p>best)best=p;}
                    if(best==1)break;
                }
                if(best==1||h==H)break;
            }
        }
        if(count>0){sum[r&1]+=submit(r,many);found++;}
        if(!(r%100)){printf("# progress %d %d %.10f %.10f\n",r,found,sum[0],sum[1]);fflush((void*)0);}
    }
    printf("# end %d %d %.10f %.10f\n",hi,found,sum[0],sum[1]);
    return 0;
}
#endif

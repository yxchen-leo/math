#include "ram67.c"
// Enumerate counterexamples in a partial triangle-free completion.
static int lab[N][N],st[100],count_,limit_,len_,q_,*out_;
static set soft[N];
static void dfs(set x,set selected,int k,int cost){
    while(pop(x)>=k && count_<limit_){
        if(k>2 && pop(x)<2*k){
            int room=pop(x)-k; set tmp=x;
            while(tmp){
                int i=low(tmp);tmp&=tmp-1;
                set e=tmp&G[i];
                if(e){if(--room<0)return;tmp&=~(e&-e);}
            }
        }
        int a=low(x);x&=x-1;
        set new=selected&soft[a];
        int n=cost+pop(new);
        if(n>q_)continue;
        if(n==q_ && k>1 && pop(x&~(soft[a]|G[a]))<k-1)continue;
        int l=cost;
        while(new){int b=low(new);new&=new-1;st[l++]=lab[a][b];}
        if(k==1){
            count_++;
            for(int j=0;j<n;j++)out_[len_++]=st[j];out_[len_++]=0;
            if(!n){count_=limit_;return;}
            continue;
        }
        set rest=x&~G[a];
        if(n==q_){
            set p=selected|bit(a);
            while(p){rest&=~soft[low(p)];p&=p-1;}
        }
        dfs(rest,selected|bit(a),k-1,n);
    }
}
EXPORT void varlabels(int*d){
    for(int a=0;a<N;a++){
        soft[a]=0;
        for(int b=0;b<N;b++){
            lab[a][b]=*d++;
            if(lab[a][b])soft[a]|=bit(b);
        }
    }
}
EXPORT int conflicts(u64 *data,int q,int limit,int *out){
    for(int i=0;i<N;i++)G[i]=data[2*i]|(set)data[2*i+1]<<64;
    q_=q;limit_=limit;out_=out;count_=0;len_=0;
    dfs(ALL,0,14,0);
    return len_;
}


/* Count the rotated search by an independent, non-rotating method.
   This uses sections.c but neither axes.c nor hybrid.c. */
#include "sections.c"

EX int all_moments(L *range, L dmin, L dmax,L *out){
    W lo=((W)range[0]<<64)|range[1];
    W hi=((W)range[2]<<64)|range[3];
    if(!skip || !dmin || dmax>cap || dmax>15848931 ||
       lo>=hi || hi>=((W)1<<120) || dmin>dmax)return 0;
    for(L d=dmin;d<=dmax;d++){
        if(skip[d])continue;
        W d5=(W)d*d*d*d*d;
        W top=hi/d5,bottom=lo/d5;
        L a=(L)1<<40,c=a;
        for(L b=1;b<=cap;b++){
            if(skip[b])continue;
            W b4=(W)b*b*b*b;
            if(b4>top)break;
            if(!coprime((I)b,(I)d))continue;
            a=trunc_root(top/b4,a);
            c=bottom?trunc_root(bottom/b4,c):0;
            if(a<c)return 0;
            if(a==c)continue;
            L cnt=a-c;
            L sa=(L)(((W)a+c+1)*cnt/2);
            out[0]+=cnt;
            out[1]+=sa;
            out[2]+=cnt*b;
            out[3]+=cnt*d;
            out[4]+=sa*b;
            out[5]++;
        }
    }
    return 1;
}

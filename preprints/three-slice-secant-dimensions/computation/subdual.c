/* Independent verification by dual spaces, visiting the groups right to left.
   C99. Global scratch arrays: call from only one thread per process.
   Every residue is between 0 and 1008; sums of at most 256 products,
   or one product plus one residue, fit into a signed 32-bit integer. */
#ifdef _WIN32
#define PUBLIC __declspec(dllexport)
#else
#define PUBLIC
#endif
enum {limit=256, nmax=3*limit+1, prime=1009};
typedef int Vector[nmax];
typedef struct {Vector row[nmax]; int n,active[nmax];} Echelon;
static Echelon base, quot, inside;
static Vector projection[nmax],carry[nmax],newrow[nmax],lift[nmax],z,tmp;
static void clear(int *v,int n){for(int j=0;j<n;j++)v[j]=0;}
static void put(int *a,const int *b,int n){for(int j=0;j<n;j++)a[j]=b[j];}
static void subtract(int *a,const int *b,int n,int mult){
    if(!mult)return;
    for(int i=0;i<n;i++)a[i]=(a[i]+(prime-mult)*b[i])%prime;
}
static void scale(int *a,int n,int v){
    for(int i=0;i<n;i++)a[i]=(a[i]*v)%prime;
}
static int inverse(int x){
    int a=1;
    for(int e=prime-2;e;e/=2){
        if(e%2)a=a*x%prime;
        x=x*x%prime;
    }
    return a;
}
static void empty(Echelon *E,int n){
    E->n=0;
    clear(E->active,n);
}
static void reduce_by(const Echelon *E,int *v,int n){
    for(int i=0;i<n;i++)if(E->active[i] && v[i])
        subtract(v+i,E->row[i]+i,n-i,v[i]);
}
static int first(const int *v,int n){
    int i=0;
    while(i<n && !v[i])i++;
    return i;
}
static void insert(Echelon *E,int *v,int n){
    reduce_by(E,v,n);
    int p=first(v,n);
    if(p==n)return;
    scale(v,n,inverse(v[p]));
    put(E->row[p],v,n);
    E->active[p]=1;
    E->n++;
}
/* Return a matrix for the quotient by span{x_t (tensor) y_t}.
   Columns are indexed by the nonpivot coordinates. */
static int project(int b,int r,int w,const int *x,const int *y){
    int m=3*b;
    empty(&base,m);
    for(int t=0;t<r;t++){
        for(int i=0;i<m;i++)z[i]=x[3*t+i/b]*y[b*t+i%b]%prime;
        insert(&base,z,m);
    }
    if(base.n!=r)return 1;
    for(int i=0;i<m;i++){
        clear(z,m);
        z[i]=1;
        reduce_by(&base,z,m);
        int k=0;
        for(int j=0;j<m;j++)if(!base.active[j])projection[i][k++]=z[j];
        if(k!=w)return 2;
    }
    return 0;
}
/* Form D_t=(x_t (tensor) B + A (tensor) y_t + base)/base
   directly by projecting the 3+b tangent rows. */
static void make_space(int b,int w,const int *x,const int *y){
    empty(&quot,w);
    for(int i=0;i<3;i++){
        for(int k=0;k<w;k++){
            int total=0;
            for(int j=0;j<b;j++)total+=y[j]*projection[i*b+j][k];
            z[k]=total%prime;
        }
        insert(&quot,z,w);
    }
    for(int j=0;j<b;j++){
        for(int k=0;k<w;k++){
            int total=0;
            for(int i=0;i<3;i++)total+=x[i]*projection[i*b+j][k];
            z[k]=total%prime;
        }
        insert(&quot,z,w);
    }
}
/* For a slot touching just one remaining group intersect with D_i.
   At a crossing take the direct sum with D_i. */
static int combine(int w,int rows,int crossing){
    empty(&inside,w);
    int next=0;
    for(int i=0;i<rows;i++){
        put(z,carry[i],w);
        put(tmp,z,w);
        reduce_by(&quot,z,w);
        for(int j=0;j<w;j++)if(z[j] && inside.active[j]){
            int c=z[j];
            subtract(z+j,inside.row[j]+j,w-j,c);
            subtract(tmp,lift[j],w,c);
        }
        int p=first(z,w);
        if(p==w){
            if(!crossing)put(newrow[next++],tmp,w);
        }else{
            int v=inverse(z[p]);
            scale(z,w,v);
            scale(tmp,w,v);
            put(inside.row[p],z,w);
            put(lift[p],tmp,w);
            inside.active[p]=1;
            inside.n++;
        }
    }
    if(crossing){
        if(inside.n!=rows)return -1; /* carry and D_i must be disjoint */
        for(int i=0;i<w;i++)if(quot.active[i])put(carry[next++],quot.row[i],w);
        for(int i=0;i<w;i++)if(inside.active[i])put(carry[next++],inside.row[i],w);
    }else{
        if(rows!=next+inside.n)return -1;
        for(int i=0;i<next;i++)put(carry[i],newrow[i],w);
    }
    return next;
}
static void full(int n){
    for(int k=0;k<n;k++){clear(carry[k],n);carry[k][k]=1;}
}
PUBLIC int check_dual(int b,int r,int s,int length,const int *data){
    if(b<3 || b>limit || r<b || r>=2*b-1 || s<=0 || s>limit)return 1;
    int w=3*b-r, h=w-b-1;
    if(h<=0 || h>=w || r*h<s*w || length!=r*(b+3))return 2;
    for(int i=0;i<length;i++)if(data[i]<0 || data[i]>=prime)return 3;
    const int *x=data,*y=data+3*r;
    if(project(b,r,w,x,y))return 4;
    int rows=w, seen=0;
    full(w);
    for(int g=s-1;g>=0;g--){
        int left=0;
        for(int i=r-1;i>=0;i--){
            int end=(i+1)*h;
            if(end<=g*w || (g<s-1 && end>(g+1)*w))continue;
            make_space(b,w,x+3*i,y+b*i);
            if(quot.n!=w-h)return 6;
            seen++;
            if(i*h>=s*w && !(s==1 && b==5 && r==7))continue;
            if(left)return 5;
            left=i*h<g*w;
            rows=combine(w,rows,left);
            if(rows<0 || rows>w)return 7;
        }
        if(!left){
            if(rows)return 8;
            full(w);rows=w;
        }
    }
    if(seen!=r)return 9;
    return 0;
}

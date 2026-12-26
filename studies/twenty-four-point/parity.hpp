// Two invariant subspaces of the involution exchanging opposite indices.
// Use the isometric embeddings with rows (+1, sign)/sqrt(2) on each pair.
namespace parity {
constexpr int half=n/2;
constexpr int rep[half]={0,1,2,3,8,9,10,11,12,13,14,22};
int mate(int i){return i+sizes[g(i)]/2;}
constexpr I even100=940, odd100=1800;
constexpr I radius=322*S/1000, shortEdge=333*S/1000+1;
I covered=0, maxTransfer=0;
struct Edge {
    int i,j,sign;
    array<I,5> w;
};
using Edges=array<Edge,276>;
struct Block {
    Edges edges;
    Mat a{};
    // The compressed lower matrix has no additional rounding. Antipodal
    // symmetries of the full integer matrix are checked at construction.
    Block(const Mat &A,const Weights &w,int sign){
        int label[n]{},s[n]{};
        for(int i=0;i<half;i++){
            int j=rep[i],k=mate(j);
            label[j]=label[k]=i;s[j]=1;s[k]=sign;
        }
        int m=0;
        for(int i=0;i<n;i++)for(int j=0;j<i;j++)
            edges[m++]={label[i],label[j],s[i]*s[j],w[i][j]};
        for(int i=0;i<n;i++)for(int j=0;j<n;j++){
            int p=rep[i%half]+(i/half)*n,q=rep[j%half]+(j/half)*n;
            int u=mate(p%n)+(i/half)*n,v=mate(q%n)+(j/half)*n;
            need(A[p][q]==A[u][v] && A[u][q]==A[p][v],"block symmetry");
            a[i][j]=A[p][q]+sign*A[p][v];
        }
        positive(a,n);
    }

    // Floating point is confined to proposing Q.
    DMat action(const DMat& X,I c){
        DMat Y{};
        for(int i=0;i<n;i++)for(int k=0;k<n;k++){
            double h=double(a[i][k])/T;
            for(int j=0;j<n;j++)Y[i][j]+=h*X[k][j];
        }
        for(int i=0;i<n;i++)for(int j=0;j<=i;j++)
            Y[i][j]=Y[j][i]=c*.005*(Y[i][j]+Y[j][i]);
        for(auto &[i,j,s,w]:edges){
            double t[3]{};
            for(int p:{0,half})for(int q:{0,half}){
                double x=(X[i+p][i+q]+X[j+p][j+q]-s*(X[i+p][j+q]+X[j+p][i+q]))/(4*T);
                for(int h=0;h<3;h++)t[h]+=w[h+(p+q)/half]*x;
            }
            for(int p:{0,half})for(int q:{0,half}){
                double h=t[(p+q)/half];
                Y[i+p][i+q]-=h;Y[j+p][j+q]-=h;
                Y[i+p][j+q]+=s*h;Y[j+p][i+q]+=s*h;
            }
        }
        return Y;
    }
    Mat proposeQ(I c){
        DMat R{},X{};
        for(int i=0;i<n;i++)R[i][i]=1;
        DMat D=R;
        double r=n;
        for(int k=0;k<120;k++){
            DMat Y=action(D,c);
            double alpha=r/dot(D,Y);
            for(int i=0;i<n;i++)for(int j=0;j<n;j++){
                X[i][j]+=alpha*D[i][j];
                R[i][j]-=alpha*Y[i][j];
            }
            double next=dot(R,R);
            if(next<.25)break;
            for(int i=0;i<n;i++)for(int j=0;j<n;j++)D[i][j]=R[i][j]+next/r*D[i][j];
            r=next;
        }
        Mat Q{};
        double scale=1;
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)scale=max(scale,abs(X[i][j]));
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)
            Q[i][j]=encode((X[i][j]+X[j][i])*.5/scale,T);
        return Q;
    }
    void prove(I c){
        Mat Q=proposeQ(c),M{};
        positive(Q,n);
        for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
            W h=0;
            for(int k=0;k<n;k++)h+=W(a[i][k])*Q[k][j]+W(Q[i][k])*a[k][j];
            M[i][j]=M[j][i]=checked(h*c/(200*T))-(i==j?100000:0);
        }
        for(auto &[i,j,s,w]:edges){
            W t[3]{};
            for(int p:{0,half})for(int q:{0,half}){
                I x=Q[i+p][i+q]+Q[j+p][j+q]-s*(Q[i+p][j+q]+Q[j+p][i+q]);
                for(int h=0;h<3;h++)t[h]+=W(w[h+(p+q)/half])*x;
            }
            for(int p:{0,half})for(int q:{0,half}){
                I h=checked(t[(p+q)/half]/(4*T));
                M[i+p][i+q]-=h;M[j+p][j+q]-=h;
                M[i+p][j+q]+=s*h;M[j+p][i+q]+=s*h;
            }
        }
        positive(M,n);
    }
};

void visitCell(I a,I b,I dx,I dy,int depth){
    ++covered;
    Chart Z(a,b);
    I dist=templateError(Z);
    I transfer=dist+6*dx/5+1+5*dy;
    I p[3]={5*dy+err,err,dx+dy+err};
    I M=4*err,p2=0;
    for(int k=0;k<3;k++){
        p2+=up(p[k],p[k]);
        M+=4*up(up(abs(Z.tau[k]),root(sizes[k]*S)),p[k]);
    }
    // The determinant condition is independent of the phase cell.
    I s=987*S/1000+1;
    I low=S/5-transfer-1;
    if(transfer>3*S/1000 || low<=0 ||
       product(2*(S-s)/5,product(low,low))<=M+up(2*S+30*s,p2)){
        need(depth<8 && dx%2==0 && dy%2==0,"parity cover");
        for(int i:{-1,1})for(int j:{-1,1})
            visitCell(a+i*dx/2,b+j*dy/2,dx/2,dy/2,depth+1);
        return;
    }
    maxTransfer=max(maxTransfer,transfer);
    positive(Z.lower(2*S,2*T/5+1));
    for(int i:rep){
        V t=Z.z[i]+Z.z[mate(i)];
        need(t.x==0 && t.y==0,"antipodal reference");
        if(i!=22)need(Z.d[mate(i)][i]>S,"diameter");
    }
    I central=(Z.z[22]*Z.w[22].conj()).x;
    need(central>22*S/100 && central<24*S/100,"center direction");
    Mat A=Z.lower(32*S,0);
    Weights w{};
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)w[i][j]=Z.coefficients(i,j);
    Block(A,w,-1).prove(even100);
    Block(A,w,1).prove(odd100);
}
void run(){
    // Short edges have increment at most .333. Only the large
    // diameters need the larger sqrt(2) * radius cap.
    need(up(shortEdge,shortEdge)<2*product(236*S/1000,236*S/1000),"short edges");
    fillCaps(236*S/1000);
    fillCaps(radius,100);
    constexpr I dx=204*S/131072,dy=58*S/131072;
    for(int i=shard;i<64;i+=shards)for(int j=-128;j<128;j++){
        try{visitCell((2*i+1)*dx,(2*j+1)*dy,dx,dy,0);}
        catch(exception &e){cerr<<"parity "<<i<<" "<<j<<" "<<covered<<" "<<e.what()<<"\n";throw;}
    }
}
}

// Local comparisons on the two-dimensional space of orientations.
// Floating point proposes centers and approximate inverses. The tests use integers.
#include <algorithm>
#include <array>
#include <cmath>
#include <complex>
#include <iostream>
#include <stdexcept>
using namespace std;
using I = long long;
using W = __int128;
using C = complex<double>;
constexpr int n=24, N=48;
constexpr I S=1LL<<49, T=1LL<<35;
constexpr int first[]={0,8,22}, sizes[]={8,14,2};
void need(bool ok,const char* msg){ if(!ok)throw runtime_error(msg); }
I checked(W x) {
    need(x>=-(W(1)<<61)&&x<=(W(1)<<61),"integer bound");
    return I(x);
}
I product(I a,I b){return checked(W(a)*b/S);}
I ratio(I a,I b){need(b>0,"division");return checked(W(a)*S/b);}
I up(I a,I b){need(a>=0&&b>=0,"upper product");return product(a,b)+1;}
I root(I a){
    need(a>=0,"root");
    I x=I(sqrt(double(a)*S));
    while(W(x)*x<W(a)*S)++x;
    while(x>0&&W(x-1)*(x-1)>=W(a)*S)--x;
    return x;
}
struct V {
    I x=0,y=0;
    V operator+(V b)const{return {x+b.x,y+b.y};}
    V operator-(V b)const{return {x-b.x,y-b.y};}
    V operator*(V b)const{return {product(x,b.x)-product(y,b.y),product(x,b.y)+product(y,b.x)};}
    V conj()const{return {x,-y};}
    I mass()const{return product(x,x)+product(y,y);}
    C dbl()const{return C(double(x)/S,double(y)/S);}
};
V unit[n],peak[n];
int g(int i){return i<8?0:i<22?1:2;}
V rot(I x){
    I a=product(x,x);
    return {ratio(S-a,S+a),ratio(2*x,S+a)};
}
I logd(I a){
    need(a>S/6 && a<8*S,"log domain");
    I z=ratio(a-S,a+S),q=z,total=0;
    for(int j=1;j<=123;j+=2){total+=q/j;q=product(product(q,z),z);}
    return 2*total;
}
using Mat=array<array<I,N>,N>;
using DMat=array<array<double,N>,N>;
using Vec=array<I,N>;
void positive(Mat M,int size=N){
    for(int k=0;k<size;k++){
        I pivot=M[k][k];
        need(pivot>0,"nonpositive pivot");
        for(int i=k+1;i<size;i++){
            for(int j=k+1;j<=i;j++)
                M[i][j]=checked(W(M[i][j])-W(M[i][k])*M[j][k]/pivot);
            M[i][i]-=size;
        }
    }
}
I encode(double x,I scale){
    need(isfinite(x) && abs(x)<8,"bad proposal");
    return llround(x*scale);
}

// Projected critical point. The result is only a proposal.
void propose(V w[],V z[]){
    C a[n],u[n];
    for(int i=0;i<n;i++){
        u[i]=w[i].dbl();
        double c=real(pow(u[i]*conj(w[22].dbl()),2));
        double r=i<8?.691+.054*c:i<22?1.197+.013*c+.021*real(pow(u[i]*conj(w[0].dbl()),8)):.227;
        a[i]=r*u[i];
    }
    constexpr int m=N+3;
    for(int it=0;it<12;it++){
        double M[m][m+1]={};
        for(int i=0;i<n;i++){
            M[i][i]=M[i+n][i+n]=11.5;
            M[i][m]=-11.5*a[i].real();
            M[i+n][m]=-11.5*a[i].imag();
            int k=N+g(i);
            M[k][i]=M[i][k]=-u[i].imag();
            M[k][i+n]=M[i+n][k]=u[i].real();
            M[k][m]-=imag(conj(u[i])*a[i]);
        }
        for(int i=0;i<n;i++)for(int j=0;j<i;j++){
            C v=1./(a[i]-a[j]),h=v*v;
            M[i][m]+=v.real();M[i+n][m]-=v.imag();
            M[j][m]-=v.real();M[j+n][m]+=v.imag();
            for(int l:{i,j})for(int r:{i,j}){
                int s=l==r?1:-1;
                M[l][r]+=s*h.real(); M[l+n][r+n]-=s*h.real();
                M[l+n][r]-=s*h.imag(); M[l][r+n]-=s*h.imag();
            }
        }
        for(int i=0;i<m;i++){
            for(int k=i+1;k<m;k++)if(abs(M[k][i])>abs(M[i][i]))swap(M[k],M[i]);
            for(int k=i+1;k<m;k++){
                double b=M[k][i]/M[i][i];
                for(int j=i+1;j<=m;j++)M[k][j]-=b*M[i][j];
            }
        }
        for(int i=m-1;i>=0;i--){
            for(int j=i+1;j<m;j++)M[i][m]-=M[i][j]*M[j][m];
            M[i][m]/=M[i][i];
        }
        double err=0;
        for(int i=0;i<n;i++){
            C b(M[i][m],M[i+n][m]);a[i]+=b;err+=norm(b);
        }
        if(err<1e-28)break;
    }
    for(int i=0;i<n;i++)z[i]={encode(a[i].real(),S),encode(a[i].imag(),S)};
    for(int k=0;k<3;k++)for(int i=first[k];i<first[k]+sizes[k]/2;i++)
        z[i+sizes[k]/2]={-z[i].x,-z[i].y};
}

// The floating CG iteration only proposes a positive Lyapunov witness.
#include "anglebound.hpp"
using Weights=array<array<array<I,5>,n>,n>;
DMat action(const DMat& A,const Weights& w,I c,const DMat& X){
    DMat Y{};
    for(int i=0;i<N;i++)for(int h=0;h<N;h++){
        double k=A[i][h];
        for(int j=0;j<N;j++)Y[i][j]+=k*X[h][j];
    }
    for(int i=0;i<N;i++)for(int j=0;j<=i;j++)
        Y[i][j]=Y[j][i]=c*.5*(Y[i][j]+Y[j][i]);
    for(int i=0;i<n;i++)for(int j=0;j<i;j++){
        auto &u=w[i][j];
        double t[3]{};
        for(int p:{0,n})for(int q:{0,n}){
            double x=(X[i+p][i+q]+X[j+p][j+q]-X[i+p][j+q]-X[j+p][i+q])/T;
            for(int h=0;h<3;h++)t[h]+=u[h+(p+q)/n]*x;
        }
        for(int p:{0,n})for(int q:{0,n}){
            double h=t[(p+q)/n];
            Y[i+p][i+q]-=h;Y[j+p][j+q]-=h;
            Y[i+p][j+q]+=h;Y[j+p][i+q]+=h;
        }
    }
    return Y;
}
double dot(const DMat& A,const DMat& B){
    double d=0;
    for(int i=0;i<N;i++)for(int j=0;j<N;j++)d+=A[i][j]*B[i][j];
    return d;
}
Mat witness(const Mat& A,const Weights& w,I c){
    DMat a{},R{},X{};
    for(int i=0;i<N;i++){
        R[i][i]=1;
        for(int j=0;j<N;j++)a[i][j]=double(A[i][j])/T;
    }
    DMat D=R;
    double r=dot(R,R);
    for(int k=0;k<160;k++){
        DMat Y=action(a,w,c,D);
        double alpha=r/dot(D,Y);
        for(int i=0;i<N;i++)for(int j=0;j<N;j++){
            X[i][j]+=alpha*D[i][j];
            R[i][j]-=alpha*Y[i][j];
        }
        double next=dot(R,R);
        if(next<.2)break;
        for(int i=0;i<N;i++)for(int j=0;j<N;j++)D[i][j]=R[i][j]+next/r*D[i][j];
        r=next;
    }
    Mat Q{};
    for(int i=0;i<N;i++)for(int j=0;j<N;j++)
        Q[i][j]=encode((X[i][j]+X[j][i])*.5,T);
    return Q;
}

// Bounds on one reference, with coordinates on the S lattice.
struct Chart {
    V w[n],z[n],f[n];
    I d[n][n]{},tau[3]{},gap=0;
    Mat H{},P{};
    Chart(I a,I b){
        V B=rot(b),C0=rot(a)*B;
        for(int i=0;i<n;i++)w[i]=unit[i]*(i<8?B:i<22?V{S,0}:C0);
        propose(w,z);
        Mat h{};
        I energy=276*S, mass=0;
        for(int i=0;i<n;i++){
            need(abs(z[i].x)<2*S&&abs(z[i].y)<2*S,"coordinate range");
            mass+=z[i].mass();
            f[i]={-23*z[i].x/2,-23*z[i].y/2};
            h[i][i]=h[i+n][i+n]=23*S/2;
        }
        for(int i=0;i<n;i++)for(int j=0;j<i;j++){
            V e=z[i]-z[j];
            I m=d[i][j]=e.mass();
            need(m>S/5 && m<7*S,"reference separation");
            energy+=logd(m);
            V t{ratio(e.x,m),ratio(e.y,m)};
            f[i]=f[i]+t;f[j]=f[j]-t;
            V l=t*t;
            for(int p:{i,j})for(int q:{i,j}){
                int sign=p==q?1:-1;
                h[p][q]+=sign*l.x;h[p+n][q+n]-=sign*l.x;
                h[p+n][q]+=sign*l.y;h[p][q+n]+=sign*l.y;
            }
        }
        gap=I(W(1028614185806LL)*S/10000000000LL)-(energy-23*mass/2)-1000000;
        I residual=0;
        for(int k=0;k<3;k++){
            Vec u{};
            I h0=0,l=0;
            for(int j=first[k];j<first[k]+sizes[k];j++){
                u[j]=-w[j].y;u[j+n]=w[j].x;
                h0+=(w[j].conj()*z[j]).y;
                l+=(w[j].conj()*f[j]).y;
            }
            tau[k]=l/sizes[k];
            need(abs(tau[k])<S/10&&abs(h0)<10000,"projected gauge");
            for(int i=first[k];i<first[k]+sizes[k];i++){
                residual+=abs(f[i].x-product(u[i],tau[k]))+abs(f[i].y-product(u[i+n],tau[k]));
                for(int j=first[k];j<first[k]+sizes[k];j++)
                    for(int r:{i,i+n})for(int s:{j,j+n})
                        P[r][s]=product(u[r],u[s])/sizes[k];
            }
        }
        need(residual<100000,"projected residual");
        H=h;
    }
    Mat lower(I beta,I shift){
        Mat A{};
        for(int i=0;i<N;i++)for(int j=0;j<N;j++){
            I a=(H[i][j]+product(beta,P[i][j]))/(S/T);
            need(abs(a)<100*T,"matrix range");
            A[i][j]=a-(i==j?256+shift:0);
        }
        return A;
    }

    array<I,5> coefficients(int i,int j){
        V e=z[i]-z[j];
        W m=W(e.x)*e.x+W(e.y)*e.y;
        I k=I(sqrt(double(m))*100/S);
        need(k>=44 && k<=265 && W(k)*k*S*S<=10000*m &&
             W(k+1)*(k+1)*S*S>10000*m, "length bin");
        auto cap=caps[k];
        V r{ratio(e.x,d[i][j]),ratio(e.y,d[i][j])};
        array<I,5> w{};
        for(int h=0;h<=4;h++){
            I a=cap.radial,b=cap.transverse;
            for(int p=0;p<4;p++){
                a=product(a,p<h?r.y:r.x);
                b=product(b,p<h?r.x:-r.y);
            }
            w[h]=(a+b)/(2*(S/T));
            need(abs(w[h])<100*T,"coefficient");
        }
        return w;
    }
    void quartic(I coeff,bool sector=false){
        Mat A=lower(32*S,0),M{};
        positive(A);
        Weights w{};
        for(int i=0;i<n;i++)for(int j=0;j<i;j++){
            w[i][j]=coefficients(i,j);
        }
        if(sector){
            for(int i=0;i<n;i++)for(int j=0;j<i;j++){
                V e=z[i]-z[j];
                W m=W(e.x)*e.x+W(e.y)*e.y;
                if(10000*m>=66*66*W(S)*S)continue;
                I v[]={-ratio(e.y,d[i][j]),ratio(e.x,d[i][j])};
                for(int p:{0,n})for(int q:{0,n}){
                    I b=product(v[p/n],v[q/n])*42/(1000*(S/T));
                    A[i+p][i+q]-=b;A[j+p][j+q]-=b;
                    A[i+p][j+q]+=b;A[j+p][i+q]+=b;
                }
            }
            Mat test=A;
            for(int i=0;i<N;i++){
                A[i][i]-=256;
                test[i][i]-=256+T/8;
            }
            positive(test);
        }
        Mat Q=witness(A,w,coeff);
        positive(Q);
        // Check c(AQ+QA)/2 - sum_e w_e B_e Q B_e > 0 exactly.
        for(int i=0;i<N;i++)for(int j=0;j<=i;j++){
            W h=0;
            for(int k=0;k<N;k++)h+=W(A[i][k])*Q[k][j]+W(Q[i][k])*A[k][j];
            M[i][j]=M[j][i]=checked(h*coeff/(2*T))-(i==j?100000:0);
        }
        for(int i=0;i<n;i++)for(int j=0;j<i;j++){
            W t[3]{};
            for(int p:{0,n})for(int q:{0,n}){
                I x=Q[i+p][i+q]+Q[j+p][j+q]-Q[i+p][j+q]-Q[j+p][i+q];
                for(int h=0;h<3;h++)t[h]+=W(w[i][j][h+(p+q)/n])*x;
            }
            for(int p:{0,n})for(int q:{0,n}){
                I h=checked(t[(p+q)/n]/T);
                M[i+p][i+q]-=h;M[j+p][j+q]-=h;
                M[i+p][j+q]+=h;M[j+p][i+q]+=h;
            }
        }
        positive(M);
    }
    I peakDistance(){
        I a=0;
        for(int i=0;i<n;i++)a+=(z[i]-peak[i]).mass()+2;
        return root(a)+1000;
    }
};


constexpr I R0=213*S/1000, coeff=22;
constexpr I err=S/1000000000+1;
int shard=0, shards=1;
I cases=0, skipped=0, closePeak=0, maxDepth=0, worst=0;
struct Mode { int group, a, b, amplitude; };
constexpr Mode modes[]={
    {0,0,0,690759},
    {0,-2,0,31541},
    {0,2,0,20546},
    {0,4,0,-3597},
    {0,-2,-14,-1278},
    {0,2,14,-849},
    {0,-6,0,822},
    {0,-4,0,-517},
    {0,6,0,489},
    {0,0,-14,436},
    {0,0,14,-377},
    {0,4,-14,-296},
    {0,4,14,230},
    {0,-4,-14,-160},
    {1,0,0,1197070},
    {1,-2,-2,17620},
    {1,0,-8,9454},
    {1,2,-6,5541},
    {1,2,2,-5009},
    {1,0,8,3894},
    {1,-2,6,2066},
    {1,2,10,-987},
    {1,-4,-4,-735},
    {1,4,4,-617},
    {1,-2,-10,595},
    {1,6,-2,511},
    {1,0,-16,-388},
    {1,-4,4,-317},
    {1,-2,-18,-268},
    {1,-4,12,-265},
    {1,0,16,220},
    {1,-4,-12,146},
    {1,-6,2,-130},
    {1,4,-12,113},
    {2,0,0,226913},
};

void derivatives(){
    I da[3]{},db[3]{},sumA=0,sumB=0;
    for(auto [k,p,q,c]:modes){
        da[k]+=abs(c*(p+(k==2)));
        db[k]+=abs(c*(q+(k!=1)));
    }
    for(int k=0;k<3;k++){
        sumA+=sizes[k]*da[k]*da[k];
        sumB+=sizes[k]*db[k]*db[k];
    }
    need(sumA<600000LL*600000 && sumB<2500000LL*2500000,"template derivatives");
}
V power(V w,int p){
    if(p<0)return power(w.conj(),-p);
    V z{S,0};
    while(p>0){
        if(p%2)z=z*w;
        p/=2;
        if(p)w=w*w;
    }
    return z;
}
I templateError(Chart &Z){
    I a=0;
    for(int i=0;i<n;i++){
        V in=g(i)==0?Z.w[i]:Z.w[0],out=g(i)==1?Z.w[i]:Z.w[8];
        V c=g(i)==2?Z.w[i]:Z.w[22],u=c*in.conj(),v=in*out.conj(),t{};
        for(auto [k,p,q,b]:modes)if(k==g(i)){
            V term=power(u,p)*power(v,q);
            t=t+V{checked(W(term.x)*b/1000000),checked(W(term.y)*b/1000000)};
        }
        a+=(Z.w[i]*t-Z.z[i]).mass()+2;
    }
    return root(a)+err;
}
void visit(I a,I b,I dx,I dy,int level){
    ++cases;
    maxDepth=max(maxDepth,I(level));
    Chart Z(a,b);
    positive(Z.lower(2*S,2*T/5+1));
    I dist=templateError(Z);
    worst=max(worst,dist);
    I R=209*S/1000+1+dist+6*dx/5+1+5*dy;
    if(R>R0){
        need(level<16 && dx%2==0 && dy%2==0,"entry radius");
        for(int i:{-1,1})for(int j:{-1,1})visit(a+i*dx/2,b+j*dy/2,dx/2,dy/2,level+1);
        return;
    }
    Z.quartic(coeff);
    I p[3]={5*dy+err,err,dx+dy+err};
    I M=4*err,p2=0;
    for(int k=0;k<3;k++){
        p2+=up(p[k],p[k]);
        M+=4*up(up(abs(Z.tau[k]),root(sizes[k]*S)),p[k]);
    }
    for(int it=0;it<10;it++){
        I u=coeff*up(R,R);
        need(u<S,"absorption");
        I num=M+up(2*S+30*u,p2);
        if(3*Z.gap>num){++skipped;return;}
        R=min(R,root(ratio(num,2*(S-u)/5)+1));
    }
    if(Z.peakDistance()+R<3*S/1000){++closePeak;return;}
    need(level<16 && dx%2==0 && dy%2==0,"depth");
    for(int i:{-1,1})for(int j:{-1,1})visit(a+i*dx/2,b+j*dy/2,dx/2,dy/2,level+1);
}
#include "parity.hpp"
I bends=0;
void turnCell(I a,I b,I dx,I dy,int depth){
    ++bends;
    Chart Z(a,b);
    I transfer=templateError(Z)+6*dx/5+1+5*dy;
    I p[3]={5*dy+err,err,dx+dy+err};
    I M=4*err,p2=0;
    for(int k=0;k<3;k++){
        p2+=up(p[k],p[k]);
        M+=4*up(up(abs(Z.tau[k]),root(sizes[k]*S)),p[k]);
    }
    if(transfer>53*S/10000 || M+32*p2>=S/6400){
        need(depth<6 && dx%2==0 && dy%2==0,"turn depth");
        for(int i:{-1,1})for(int j:{-1,1})turnCell(a+i*dx/2,b+j*dy/2,dx/2,dy/2,depth+1);
        return;
    }
    Z.quartic(12,true);
}
void turns(){
    fillCaps(283*S/1000,44,true);
    constexpr I dx=204*S/131072,dy=58*S/131072;
    for(int i=shard;i<64;i+=shards)for(int j=-128;j<128;j++){
        try{turnCell((2*i+1)*dx,(2*j+1)*dy,dx,dy,0);}
        catch(exception &e){cerr<<"turn "<<i<<" "<<j<<" "<<bends<<" "<<e.what()<<"\n";throw;}
    }
}
int main(int argc,char** argv){
    if(argc==3){shard=stoi(argv[1]);shards=stoi(argv[2]);}
    need(0<=shard && shard<shards && shards<=32,"mesh shard");
    derivatives();
    fillCaps(R0);
    for(V *u:{unit,peak})for(int i=0;i<n;i++){
        need(bool(cin>>u[i].x>>u[i].y),"input");
        need(abs(u[i].x)<2*S&&abs(u[i].y)<2*S,"input size");
    }
    constexpr I dx=204*S/65536, dy=58*S/65536;
    for(int i=shard;i<32;i+=shards)for(int j=-64;j<64;j++){
        try{visit((2*i+1)*dx,(2*j+1)*dy,dx,dy,0);}
        catch(exception &e){cerr<<i<<" "<<j<<" "<<cases<<" "<<worst/double(S)<<" "<<e.what()<<"\n";return 1;}
    }
    I oldNodes=scalarNodes;
    parity::run();
    I last=scalarNodes;
    turns();
    cout<<"PASS "<<cases<<" "<<skipped<<" "<<closePeak<<" "<<maxDepth<<" "<<worst<<" "<<oldNodes
        <<" "<<parity::covered<<" "<<parity::maxTransfer<<" "<<last-oldNodes<<" "<<bends<<" "<<scalarNodes-last<<"\n";
}
